module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase

@[expose] public section
noncomputable section

/-!
Independent products, lane resizing, enforcement.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {F K L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {b : Basis K} {g : K →ₐ[ℚ] F} {r : Request}
  {X Y : Stock F (L → 𝓞 K)}

local notation "e" => r.sector.axis

lemma Fits.continues (hx : Fits b g r X) (h : X.Continues e Y) (hr : Y.Ready e) :
    Fits b g r Y where
  ready := hr
  free d hd := h.free (hx.free d hd)
  cube := h.values.symm ▸ hx.cube
  tagged i := (hx.tagged i).continues h

lemma fits_promote
    (free : ∀ d ∈ r.sector.dirs, X.entropy d = 0)
    (cube : ∀ a ∈ X.values, ∀ i, InCube b r.side (a i))
    (tag : ∀ i, X.Tagged e g r.stamp.band r.stamp.m (fun a => a i)) :
    Fits b g r (X.promote e) where
  ready := X.ready_promote _
  free d hd := (X.continues_promote _).free (free d hd)
  cube := (X.continues_promote e).values.symm ▸ cube
  tagged i := (tag i).continues (X.continues_promote _)

lemma Fits.possible [Finite L] [Nonempty L] (hx : Fits b g r X) :
    Possible b g r (val e X) :=
  ⟨{ Lane := L, stock := X }, hx, rfl⟩

/-- Resize lanes by replicas. -/
theorem Fits.resize [Finite L] [Nonempty L]
    (hx : Fits b g r X) (L' : Type) [Finite L'] [Nonempty L']
    (dvd : Nat.card L ∣ Nat.card L') :
    ∃ Y : Stock F (L' → 𝓞 K), Fits b g r Y ∧
      (val e Y).E = (val e X).E ∧ (val e Y).h ≤ (val e X).h := by
  obtain ⟨n, hn⟩ := dvd
  have npos : 0 < (n : ℝ) := by
    have : 0 < Nat.card L' := Nat.card_pos
    rw [hn, Nat.mul_pos_iff_of_pos_left Nat.card_pos] at this
    exact_mod_cast this
  let σ : L' ≃ Fin n × L :=
    Classical.choice (Finite.card_eq.mp (by rw [hn,Nat.card_prod,Nat.card_fin,mul_comm]))
  let f (a : Fin n → L → 𝓞 K) (j : L') := a (σ j).1 (σ j).2
  let U := Stock.pi (fun _ : Fin n => X)
  have inj : Set.InjOn f U.values := by
    intro a _ b _ h
    funext i k
    obtain ⟨j, hj⟩ := σ.surjective (i, k)
    simpa [f,hj] using congrFun h j
  refine ⟨(U.map f).promote e, fits_promote ?_ ?_ ?_, ?_, ?_⟩
  · intro d hd
    apply U.free_mapped
    simp [U,Stock.entropy_pi,hx.free d hd]
  · rw [Stock.values_map]
    rintro _ ⟨a, ha, rfl⟩ j
    rw [show U = Stock.pi _ from rfl, Stock.values_pi] at ha
    exact hx.cube _ (ha _ (Set.mem_univ (σ j).1)) _
  · intro j
    have h := (hx.tagged (σ j).2).continues (Stock.continues_pi (fun _ => X) (σ j).1 _)
    rw [Stock.tagged_map] at h ⊢
    exact h
  · dsimp only [val]
    rw [Stock.entropy_promote, U.entropy_map_eq _ inj, hn]
    simp [U,Stock.entropy_pi]
    field_simp
  · dsimp only [val]
    refine (div_le_div_of_nonneg_right (((U.map f).height_promote e).trans
      ((U.height_map _).trans (Stock.height_pi (fun _ => X)))) (Nat.cast_nonneg _)).trans_eq ?_
    simp [hn]
    field_simp

theorem Fits.enforce (hx : Fits b g r X) :
    ∃ Y : Stock F (L → 𝓞 K), Fits b g r Y ∧
      (val e Y).E = (val e X).E ∧ (val e Y).h ≤ (val e X).h ∧
      ∀ d ∈ r.sector.dirs, Y.Also d := by
  obtain ⟨Y,hc,he,hh,hr,ha⟩ := X.enforce_all (fun d : r.sector.dirs => d.val)
    (fun d => hx.free _ d.prop)
  exact ⟨Y,hx.continues (hc _) (hr _ hx.ready),by simp [val,he],
    div_le_div_of_nonneg_right hh (Nat.cast_nonneg _),fun d hd => ha ⟨d,hd⟩⟩

/-- Consumer interface: realization after divisible enlargement of lanes,
with receding holdings enforcing the sector. -/
theorem Possible.realize {q : Quote} (h : Possible b g r q) :
    ∃ n : ℕ, 0 < n ∧ ∀ (L' : Type) [Finite L'] [Nonempty L'], n ∣ Nat.card L' →
      ∃ Y : Stock F (L' → 𝓞 K), Fits b g r Y ∧
        (val e Y).E = q.E ∧ (val e Y).h ≤ q.h ∧ ∀ d ∈ r.sector.dirs, Y.Also d := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨Nat.card p.Lane,Nat.card_pos,fun L' _ _ dvd => ?_⟩
  obtain ⟨X,hx,hE,hH⟩ := hp.resize L' dvd
  obtain ⟨Y,hy,hE',hH',ha⟩ := hx.enforce
  exact ⟨Y,hy,hE'.trans hE,hH'.trans hH,ha⟩

lemma Possible.two {q q' : Quote} {r' : Request}
    (h : Possible b g r q) (h' : Possible b g r' q') :
    ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (X Y : Stock F (L → 𝓞 K)),
      Fits b g r X ∧ Fits b g r' Y ∧
      (val e X).E = q.E ∧ (val e X).h ≤ q.h ∧
      (val r'.sector.axis Y).E = q'.E ∧ (val r'.sector.axis Y).h ≤ q'.h := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨p',hp',rfl⟩ := h'
  obtain ⟨X,hx,hE,hH⟩ := hp.resize (p.Lane × p'.Lane) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
  obtain ⟨Y,hy,hE',hH'⟩ := hp'.resize (p.Lane × p'.Lane) (by rw [Nat.card_prod]; exact dvd_mul_left ..)
  exact ⟨_,inferInstance,inferInstance,X,Y,hx,hy,hE,hH,hE',hH'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
