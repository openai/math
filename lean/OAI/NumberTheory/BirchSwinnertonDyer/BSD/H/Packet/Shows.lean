module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Resize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.API

@[expose] public section
noncomputable section

/-!
Packets of signals on stocks: continuation and revelation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {b : Basis K} {g : K →ₐ[ℚ] F} {r : Request}

/-- Signal bundle which, if extracted, yields a packet. -/
structure Shows (b : Basis K) (g : K →ₐ[ℚ] F) (r : Request)
    (X : Stock F A) (x : A → L → 𝓞 K) : Prop where
  free (d) : d ∈ r.sector.dirs → (X.map x).entropy d = 0
  cube : ∀ a ∈ X.values, ∀ i, InCube b r.side (x a i)
  tag (i : L) : X.Tagged r.sector.axis g r.stamp.band r.stamp.m (fun a => x a i)

lemma Fits.shows {X : Stock F (L → 𝓞 K)} (hx : Fits b g r X) :
    Shows b g r X id := ⟨hx.free, hx.cube, hx.tagged⟩

/-- Real lane count. -/
def size (L : Type) := (Nat.card L : ℝ)

lemma size_pos (L : Type) [Finite L] [Nonempty L] : 0 < size L :=
  Nat.cast_pos.mpr Nat.card_pos

lemma size_prod : size (A × B) = size A * size B := by simp [size]
lemma size_card [Fintype L] : size L = Fintype.card L := by simp [size]

omit [NumberField K] in
lemma size_mul_E [Finite L] [Nonempty L] (e : Axis) (X : Stock F (L → 𝓞 K)) :
    size L * (val e X).E = X.entropy e.val :=
  mul_div_cancel₀ _ (size_pos L).ne'

omit [NumberField K] in
lemma size_mul_h [Finite L] [Nonempty L] (e : Axis) (X : Stock F (L → 𝓞 K)) :
    size L * (val e X).h = X.height :=
  mul_div_cancel₀ _ (size_pos L).ne'

namespace Shows
variable {X : Stock F A} {x : A → L → 𝓞 K}
local notation "e" => r.sector.axis

lemma via (h : Shows b g r X x) {Y : Stock F B} {y : B → L → 𝓞 K}
    (hy : (X.map x).Continues e (Y.map y)) : Shows b g r Y y where
  free d hd := hy.free (h.free d hd)
  cube a ha := by
    have : y a ∈ (X.map x).values := by
      rw [← hy.values,Stock.values_map]
      exact Set.mem_image_of_mem _ ha
    rw [Stock.values_map] at this
    obtain ⟨a',ha',eq⟩ := this
    rw [← eq]
    exact h.cube a' ha'
  tag i := (h.tag i).of_signal (hy.map (· i))

lemma continues (h : Shows b g r X x) {Y : Stock F A}
    (hy : X.Continues e Y) : Shows b g r Y x := h.via (hy.map _)

lemma pull (h : Shows b g r X x) {Y : Stock F B} {f : B → A}
    (hy : X.Continues e (Y.map f)) : Shows b g r Y (x ∘ f) := h.via (hy.map x)

lemma stack [Finite B] {x : B → A → L → 𝓞 K} (h : ∀ i, Shows b g r X (x i)) :
    Shows b g r X (fun a (p : B × L) => x p.1 a p.2) where
  free d hd := by
    let _ := Fintype.ofFinite B
    have k := X.free_tuple (fun a i => x i a) d (fun i => (h i).free d hd)
    have m := (X.map (fun a i => x i a)).free_mapped k (fun f (p : B × L) => f p.1 p.2)
    rw [Stock.map_map] at m
    exact m
  cube a ha p := (h p.1).cube a ha p.2
  tag p := (h p.1).tag p.2

variable [Finite L] [Nonempty L]

lemma possible (h : Shows b g r X x) :
    ∃ q, Possible b g r q ∧ size L * q.E = (X.map x).entropy (e).val ∧
      size L * q.h ≤ X.height := by
  have k : Fits b g r ((X.map x).promote e) := by
    apply fits_promote h.free
    · rw [Stock.values_map]
      rintro _ ⟨a, ha, rfl⟩
      exact h.cube a ha
    · intro i
      rw [Stock.tagged_map]
      exact h.tag i
  refine ⟨_, k.possible, ?_, ?_⟩
  · rw [size_mul_E, Stock.entropy_promote]
  · rw [size_mul_h]
    exact ((X.map x).height_promote e).trans (X.height_map x)

lemma replicas [Finite B] [Nonempty B] (Z : Stock F (B → L → 𝓞 K))
    (h : ∀ i, Shows b g r Z (fun a => a i)) :
    ∃ q, Possible b g r q ∧ size L * q.E = Z.entropy (e).val / size B ∧
      size L * q.h ≤ Z.height / size B := by
  let f (a : B → L → 𝓞 K) (p : B × L) := a p.1 p.2
  have h' : Shows b g r Z f := stack h
  have inj : Set.InjOn f Z.values := fun _ _ _ _ h =>
    funext fun i => funext fun j => congrFun h (i,j)
  obtain ⟨q,hq,hE,hH⟩ := h'.possible
  rw [Z.entropy_map_eq _ inj] at hE
  rw [size_prod,mul_assoc] at hE hH
  exact ⟨q,hq,by rw [← hE,mul_div_cancel_left₀ _ (size_pos B).ne'], (le_div_iff₀' (size_pos B)).2 hH⟩

lemma reveal (h : Shows b g r X x) (hr : X.Ready e) {ε : ℝ} (hε : 0 < ε) :
    ∃ q Y, Possible b g r q ∧ Stock.Ready Y e ∧ X.Continues e Y ∧
      (Y.map x).Also (e).val ∧
      size L * q.E = (X.map x).entropy (e).val ∧
      Y.entropy (e).val + size L * q.E = X.entropy (e).val ∧
      Y.height + size L * q.h ≤ X.height + ε := by
  obtain ⟨Y,I,_,_,Z,hY,_,hc,hZ,ha,hE,hE',hH⟩ := X.reveal hr x hε
  obtain ⟨q,hq,hqE,hqH⟩ := replicas Z (fun i => h.via (hZ i))
  rw [hE',size_card (L := I),mul_div_cancel_left₀ _ (by positivity)] at hqE
  rw [size_card (L := I)] at hqH
  exact ⟨q,Y,hq,hY,hc,ha,hqE, by rw [hE,hqE,sub_add_cancel],
    (add_le_add le_rfl hqH).trans hH⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Shows
