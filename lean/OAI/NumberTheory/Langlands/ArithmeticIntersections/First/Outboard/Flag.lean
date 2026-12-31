module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk.EntryShift

/-!
# Galois effect on digit slots
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open ArithmeticGeometry.Langlands
open _root_.NumberField OrdFrame Filter
open scoped Ac
variable {o : OrdFrame} {F : GField} (σ : F.G)

/-- Coefficient action by σ carries profile Y to X. In particular,
branch h to branch hσ⁻¹ (inverse indices). -/
def Turns (X Y : Profile F.G) : Prop :=
  ∀ t g, X (t,σ * g) = Y (t,g)

def flag (m : o.Axes) : Op F m F m :=
  fun _ => AddMonoidHom.mk' (fun z j => RingOfIntegers.mapRingHom σ.toRingHom (z j))
    (fun _ _ => funext fun _ => map_add ..)

lemma flag_fits (m : o.Axes) {a b} (h : a ≤ b) : Fits (flag σ m) a b := by
  rintro A x ⟨g,hg⟩
  refine Controlled.mono ⟨g,?_⟩ h
  filter_upwards [hg] with i hi z j
  refine le_trans ?_ (hi z j)
  change house (σ (x i z j)) ≤ _
  rw [house_eq_sup',house_eq_sup', NNReal.coe_le_coe]
  refine Finset.sup'_le _ _ (fun τ _ => ?_)
  exact Finset.le_sup' (fun τ : F →+* ℂ => nnnorm (τ (x i z j))) (Finset.mem_univ (τ.comp σ.toRingHom))

def flagBar (p : Nat.Primes) (m : o.Axes) : Typebar p (flag σ m) where
  map _ := LinearMap.pi fun j =>
    (AinfOrder.map p σ.toRingHom).toLinearMap.comp (LinearMap.proj j)
  coe _ z := funext fun j => AinfOrder.map_right p σ.toRingHom (z j)

variable [BoxBranchAPI] {p : Nat.Primes} (ι : F →+* Cp p)

lemma seed_flag (i : ℤ) (g : F.G) :
    Associated (seed ι (i,σ*g)) (AinfOrder.map p σ.toRingHom (seed ι (i,g))) := by
  let S := {τ : F →+* Cp p // τ.comp σ.toRingHom = readColor ι g}
  have e : (readColor ι (σ*g)).comp σ.toRingHom = readColor ι g := by
    ext x
    simp [readColor]
  let : Unique S := ⟨⟨⟨_,e⟩⟩, fun τ => Subtype.ext <| RingHom.ext fun y => by
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact DFunLike.congr_fun (τ.2.trans e.symm) x⟩
  have k := BoxBranchAPI.extension σ.toRingHom (readColor ι g) (-i)
  rw [Fintype.prod_unique] at k
  exact k

variable {σ} {X Y : Profile F.G}

lemma Turns.word_turn (h : Turns σ X Y) (u : ℝ) (n : ℕ) :
    Associated (word ι (rollN X p u n))
      (AinfOrder.map p σ.toRingHom (word ι (rollN Y p u n))) := by
  let e := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.mulLeft σ)
  have k (z) : rollN X p u n (e z) = rollN Y p u n z := by
    rw [rollN_apply,rollN_apply,Profile.roll_apply,Profile.roll_apply]
    change ⌈_ * X (_,σ * z.2)⌉₊ = _
    rw [h]
    rfl
  have hg : ∏ z ∈ (rollN Y p u n).support, seed ι (e z) ^ rollN Y p u n z =
      word ι (rollN X p u n) :=
    Finset.prod_equiv e (fun _ => by simp only [Finsupp.mem_support_iff, k])
      (fun _ _ => by rw [k])
  rw [← hg,word,Finsupp.prod,map_prod]
  refine Associated.prod _ _ _ fun z _ => ?_
  rw [map_pow]
  exact (seed_flag σ ι z.1 z.2).pow_pow

lemma Turns.ideal_map (h : Turns σ X Y) (H : ℝ) (i : ℕ) (u : ℝ) :
    Ideal.map (AinfOrder.map p σ.toRingHom) (slotIdeal ι Y 0 H i u) ≤
      slotIdeal ι X 0 H i u := by
  simp only [slotIdeal,Pi.zero_apply,pow_zero,one_mul, boxSlice,boxPair,Ideal.map_span,
    Set.image_insert_eq,Set.image_singleton,boxScale,AlgHom.commutes]
  exact boxPair_mono (h.word_turn ι ..).dvd (dvd_refl _)

lemma Turns.entry [Fire] {L : Disk o p} (h : Turns σ X Y)
    (x : L.Works (bar ι X)) (y : L.Works (bar ι Y)) (m : o.Axes)
    {a b : ℝ} (hab : a ≤ b) {U W : o.Width} (hw : W.w ≤ U.w) :
    ((L.seg a b).map (arrow W U (flag σ m))).push (L.entry (bar ι X) m U a b) ≤
      L.entry (bar ι Y) m W a b :=
  x.op_send y (flag_fits σ m hw) hab (flagBar σ p m)
    (.of_forall fun i u _ _ hz j =>
      h.ideal_map ι _ i u (Ideal.mem_map_of_mem _ (hz j)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
