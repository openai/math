module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.RoomForm
public import OAI.NumberTheory.Langlands.BlochKato.GCC.GalleryComparison
import OAI.NumberTheory.Langlands.BlochKato.GCC.Transport
import OAI.NumberTheory.Langlands.LAG.Torus

/-! # Raw tuples: angular parts conjugate into the normalized compact -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window LAG

section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Simultaneously diagonalizable, second unit has the angle of the first one. -/
def Angular (x y : (Module.End ℂ V)ˣ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (b : Module.Basis J ℂ V) (r : J → ℂˣ), ∀ j,
    x.val (b j) = (r j).val • b j ∧
    y.val (b j) = ((r j).val / ‖(r j).val‖) • b j

def angPart : ℂˣ →* ℂˣ where
  toFun u := Units.mk0 (u.val / ‖u.val‖) (by simp)
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp [mul_div_mul_comm])

lemma angPart_norm (u : ℂˣ) : ‖(angPart u).val‖ = 1 := by simp [angPart]

lemma Angular.diagonal {x y : (Module.End ℂ V)ˣ} (h : Angular x y) :
    ∃ (J : Type) (_ : Fintype J) (b : Module.Basis J ℂ V) (r : J → ℂˣ),
      LAG.diagonal b r = x ∧ LAG.diagonal b (angPart ∘ r) = y := by
  obtain ⟨J,f,b,r,a⟩ := h
  exact ⟨J,f,b,r,Units.ext (b.ext fun j => (diagonal_apply ..).trans (a j).1.symm),
    Units.ext (b.ext fun j => (diagonal_apply ..).trans (a j).2.symm)⟩


lemma Angular.compact [FiniteDimensional ℂ V]
    {x y : (Module.End ℂ V)ˣ} (h : Angular x y) : CompactElement y := by
  obtain ⟨_,_,b,r,-,rfl⟩ := h.diagonal
  exact CompactElement.diag b fun i => angPart_norm (r i)

end

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}

lemma angular_mem {w : Window ι} {x y : w.Room} (h : ∀ i, Angular (x i) (y i))
    {N : Subgroup w.Room} (c : ZClosed ℂ (N : Set w.Room)) (hx : x ∈ N) : y ∈ N := by
  let := Fintype.ofFinite w.I
  choose J f b r a z using fun i => (h i).diagonal
  let d (i : w.I) : ((Σ i, J i) → ℂˣ) →* (J i → ℂˣ) :=
    MonoidHom.pi fun j => Pi.evalMonoidHom _ ⟨i,j⟩
  let g : ((Σ i, J i) → ℂˣ) →* w.Room :=
    MonoidHom.pi fun i => (diagonal (b i)).comp (d i)
  have rg : Regular ℂ g :=
    regular_pi_iff.mpr fun i => (regular_diagonal (b i)).comp
      (show Regular ℂ (d i) from regular_pi_iff.mpr fun j => regular_apply _)
  let t (j : Σ i, J i) := r j.1 j.2
  have e : g t = x := funext a
  rw [← show g (angPart ∘ t) = y from funext z]
  have m := mem_zClosure_pow t (angPart ∘ t) (fun z hz => by
    simpa [map_prod,Function.comp_def] using congrArg angPart hz)
  refine zClosure_minimal ?_ (c.preimage rg) m
  rintro _ ⟨n,rfl⟩
  show g (t ^ n) ∈ N
  rw [map_pow,e]; exact pow_mem hx _

variable [GeoAPI] [CompactAPI]
variable {G H : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  [Group H] [TopologicalSpace H] [GalCompact H]
variable {D : Wall ι G}

/-- Complexification here is literally Zariski closure in Room. -/
theorem Restored.cx {w : Window ι} {i : w.I} (h : Restored D) (hi : Cyclo (w.x i)) :
    cx (D.toDisplay.pack w).range = w.host .bare := by
  obtain ⟨H,_,_,_,M,f,-,m,a,-,r,-⟩ := h
  have d (x : H) : x ∈ f.range ↔ M.act (w.x i) x = 1 :=
    (r x).trans (Display.dark_iff m x hi)
  have p (g : G) : M.toDisplay.pack w (f g) = D.toDisplay.pack w g :=
    funext fun _ => a _ _
  rw [← (m.all w).kernel_cx hi]
  congr 1
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    change D.toDisplay.pack w g ∈ _
    rw [← p]
    exact ⟨⟨_,rfl⟩,(d _).mp ⟨g,rfl⟩⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    obtain ⟨g,rfl⟩ := (d x).mpr h
    exact ⟨g,(p g).symm⟩

variable {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)


namespace Joint

variable (w : Window ι) (t : Slot ι F)

abbrev blank : Slot ι ℚ :=
  ⟨.trivial ℂ (AbsGal ℚ) t.val, original_of_openKer (by
    rw [FRep.openKer_iff_eventually]; exact Filter.Eventually.of_forall (fun _ => rfl))⟩

/-- Just to set up a larger room of the right shape. -/
abbrev larger := w.sum (single (blank t))

variable {w t}

def attach (x : w.Room) (y : Box t) : (larger w t).Room
  | .inl i => x i
  | .inr _ => y

variable (w t)

def together (D : Wall ι G) : KF G e →ₜ* (larger w t).Room where
  toFun k := attach (D.toDisplay.pack w k) (D.see e t k)
  map_one' := by
    ext1 i
    cases i with
    | inl i => exact congrFun (map_one (D.toDisplay.pack w)) i
    | inr => exact map_one (D.see e t)
  map_mul' x y := by
    ext1 i
    cases i with
    | inl i => exact congrFun (map_mul (D.toDisplay.pack w) x.val y.val) i
    | inr => exact map_mul (D.see e t) x y
  continuous_toFun := by
    refine continuous_pi ?_
    rintro (i|_)
    · exact (D.act (w.x i)).continuous.comp continuous_subtype_val
    · exact (D.see e t).continuous


open Factory
variable [IndGeomAPI]

lemma weighted {M : Wall ι H} (m : M.toDisplay.Framed .weighted)
    (σ : AbsGal F) :
    attach (w.orbit (e.galMap σ)) (t.val.ρ.asGroupHom σ)
      ∈ cx (together e w t M).range := by
  obtain ⟨u,h⟩ := exists_tour m
  let f (x : level ι e) : (larger w t).Room :=
    attach (fun i => eye (w.x i) x) ((render e t).ρ.asGroupHom x)
  have r : Regular ℂ f := by
    apply regular_pi_iff.mpr
    rintro (i|_)
    · exact (regular_eye (w.x i)).comp regular_subtype_val
    · exact FRep.algebraic_iff_asGroupHom.mp (render_algebraic e t)
  have a (k) : together e w t M k = f (u.west e k) := by
    ext1 i
    cases i with
    | inl i => exact (h (w.x i) k.val).symm
    | inr => exact Units.ext (h.see e t k)
  have b : f (east ι e σ) = attach (w.orbit (e.galMap σ)) (t.val.ρ.asGroupHom σ) :=
    congrArg (attach _) (Units.ext (render_east e t σ))
  rw [← b]
  change _ ∈ zClosure ℂ (Set.range _)
  exact r.mapsTo_zClosure (by rintro _ ⟨k,rfl⟩; exact ⟨k,a k⟩)
    ((u.west_dense e).mem_zClosure _)


lemma restored (h : Restored D) {i : w.I} (hi : Cyclo (w.x i))
    (σ : AbsGal F) {x : w.Room} (hx : ∀ i, Angular (w.orbit (e.galMap σ) i) (x i))
    (one : x i = 1)
    {y : Box t} (hy : Angular (t.val.ρ.asGroupHom σ) y) :
    attach x y ∈ cx (together e w t D).range := by
  obtain ⟨H,_,_,_,M,f,-,m,a,-,r,-⟩ := h
  let B := together e w t M
  let N := (larger w t).kernel (.inl i)
  have b : B.range ⊓ N ≤ (together e w t D).range := by
    rintro _ ⟨⟨⟨k,hk⟩,rfl⟩,j⟩
    obtain ⟨g,rfl⟩ := (r k).mpr ((Display.dark_iff m k hi).mpr j)
    have hg : g ∈ KF G e := by
      rw [mem_KF,← Wall.gal_eq (fun s => a s g)]
      exact (mem_KF H e _).mp hk
    refine ⟨⟨g,hg⟩,?_⟩
    ext1 l
    cases l with
    | inl l => exact (a (w.x l) g).symm
    | inr =>
      show D.see e t ⟨g,hg⟩ = M.see e t ⟨_,hk⟩
      apply Wall.see_eq
      exact fun s => (a s g).symm
  have c : IsCompact (B.range : Set (larger w t).Room) := isCompact_range B.continuous
  have d : attach x y ∈ cx (B.range ⊓ N) := by
    have : N.Normal := by unfold N Window.kernel; infer_instance
    rw [cx_inf (N := N) c kernel_closed]
    exact ⟨angular_mem (by rintro (i|_); exact hx i; exact hy)
      (cx_closed _) (weighted e w t m σ), one⟩
  exact zClosure_mono b d

end Joint

variable [IndGeomAPI]

open Joint

/-- One extra slot suffices to calibrate a character on the cyclic tab. -/
theorem Restored.raw {w : Window ι} (h : Restored D)
    {i : w.I} (hi : Cyclo (w.x i))
    (σ : AbsGal F) {x : w.Room} (hx : ∀ i, Angular (w.orbit (e.galMap σ) i) (x i))
    (one : x i = 1)
    (t : Slot ι F) {y : Box t} (hy : Angular (t.val.ρ.asGroupHom σ) y) :
    ∃ z ∈ Window.cx ((D.toDisplay.pack w).comp (KF.subtype G e)).range,
      ∃ k : KF G e, D.toDisplay.pack w k = z * x * z⁻¹ ∧
        LinearMap.trace ℂ _ (D.see e t k).val = LinearMap.trace ℂ _ y.val := by
  let A := together e w t D
  have hy' : CompactElement (attach x y) := by
    apply CompactElement.pi
    rintro (i|_)
    · exact (hx i).compact
    · exact hy.compact
  have c : IsCompact (A.range : Set (larger w t).Room) := isCompact_range A.continuous
  obtain ⟨z,hz,k,hk⟩ := cx_element c (Joint.restored e w t h hi σ hx one hy) hy'
  let f (u : (larger w t).Room) : w.Room := fun i => u (.inl i)
  have r : Regular ℂ f := by
    apply regular_pi
    intro i
    exact regular_apply _
  refine ⟨f z, ?_, k, congrArg f hk, ?_⟩
  · exact r.mapsTo_zClosure (by rintro _ ⟨k,rfl⟩; exact ⟨k,rfl⟩) hz
  · let u : Box t := z (.inr ())
    have a : D.see e t k = u * y * u⁻¹ := congrFun hk (.inr ())
    rw [a,Units.val_mul,Units.val_mul,LinearMap.trace_mul_cycle]
    simp
