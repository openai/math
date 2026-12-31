module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Playbook
public import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.ClosureHom.Factor
import OAI.NumberTheory.Langlands.BlochKato.GCC.Hearing
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! # Pairing on all tabs -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open FRep Function TopologicalSpace
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]
variable [PeriodRings] {ι : QpBar p ≃+* ℂ}
variable {A : Label p G} {B : Label p K}

open GalCompact
variable {g : G} {k : K}

variable (A B) in
def Echo (e : ClosureHom ℚ F) (g : G) (k : K) :=
  ∀ (hg : g ∈ KF G e) (hk : k ∈ KF K e) (X), Eligible X →
    (A.row e X).char ⟨g,hg⟩ = (B.row e X).char ⟨k,hk⟩

variable (A B) in
structure EscPair (g : G) (k : K) : Prop where
  gal_eq : gal G g = gal K k
  echo {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) : Echo A B e g k

lemma EscPair.symm (h : EscPair A B g k) : EscPair B A k g where
  gal_eq := h.gal_eq.symm
  echo e hk hg X x := (h.echo e hg hk X x).symm

omit [PeriodRings] in
lemma fieldTab (U : Subgroup (AbsGal ℚ)) (o : IsOpen (U : Set (AbsGal ℚ))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (e : ClosureHom ℚ L), e.range = U := by
  obtain ⟨L,_,e,f,h⟩ := ClosureHom.exists_range ⟨U,o⟩
  let := e.base.toAlgebra
  have : Module.Finite ℚ L := f
  exact ⟨_,_,NumberField.of_module_finite ℚ L,e,h⟩

omit [PeriodRings] in
lemma mem_tab (e : ClosureHom ℚ F) (g : G) : g ∈ KF G e ↔ gal G g ∈ e.range :=
  mem_KF ..

variable [GeoAPI]
variable {e : ClosureHom ℚ F}
variable {L : Type} [Field L] [NumberField L] {d : ClosureHom ℚ L}


section estimate
variable (a : Accurate ι A) (b : Accurate ι B)
include a b

lemma Echo.arc (i : MotionArc G e d) (j : MotionArc K e d) (ij : i.f = j.f)
    (hg : g ∈ KF G d) (hk : k ∈ KF K d) (h : Echo A B d g k) :
    Echo A B e (i.k * g * i.k⁻¹) (j.k * k * j.k⁻¹) := by
  intro mg mk X x
  have l := congrFun (a.arc x i).char ⟨g,hg⟩
  have r := congrFun (b.arc x j).char ⟨k,hk⟩
  rw [char_comp] at l r
  rw [ij] at l
  rw [show (⟨_,mg⟩ : KF G e) = i.mapK ⟨g,hg⟩ from Subtype.ext (i.coe_mapK ⟨g,hg⟩).symm,
    show (⟨_,mk⟩ : KF K e) = j.mapK ⟨k,hk⟩ from Subtype.ext (j.coe_mapK ⟨k,hk⟩).symm]
  exact l.symm.trans ((h hg hk _ (x.galRes j.f)).trans r)

lemma Echo.larger (de : d.range ≤ e.range) (hg : g ∈ KF G d) (hk : k ∈ KF K d)
    (h : Echo A B d g k) : Echo A B e g k := by
  obtain ⟨f,hf⟩ := e.exists_factor e.finite d de
  simpa using h.arc a b (.incl _ f hf) (.incl _ f hf) rfl hg hk


lemma EscPair.conj (h : EscPair A B g k) (x : G) (y : K) (q : gal G x = gal K y) :
    EscPair A B (x*g*x⁻¹) (y*k*y⁻¹) where
  gal_eq := by simp [h.gal_eq,q]
  echo {F} _ _ e mg mk := by
    let d := ((ClosureHom.id F).comp e).comp (.auto (gal G x))
    let i : MotionArc G e d := ⟨.id F,x,rfl⟩
    let j : MotionArc K e d := ⟨.id F,y,by rw [← q]⟩
    have hg : g ∈ KF G d := by
      obtain ⟨σ,r⟩ := (mem_KF ..).mp mg
      have u := i.gal_conjugate σ
      change e.galMap ((ClosureHom.id F).galMap σ) =
        gal G x * d.galMap σ * (gal G x)⁻¹ at u
      rw [ClosureHom.id_galMap_apply,r,map_mul,map_mul,map_inv] at u
      exact (mem_KF ..).mpr ⟨σ,(mul_left_cancel (mul_right_cancel u)).symm⟩
    have hk : k ∈ KF K d := by rwa [mem_KF,← h.gal_eq,← mem_KF]
    exact (h.echo d).arc a b i j rfl hg hk mg mk

end estimate

lemma echo_total (a : Accurate ι A) (b : Accurate ι B) (g : G) :
    ∃ k, ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F), g ∈ KF G e →
      k ∈ KF K e ∧ Echo A B e g k := by
  let S {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) : Set K :=
    {k | k ∈ KF K e ∧ Echo A B e g k}
  let I := {s : Set K // ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (e : ClosureHom ℚ L), g ∈ KF G e ∧ s = S e}
  let t {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) (mg : g ∈ KF G e) : I :=
    ⟨_,_,_,_,e,mg,rfl⟩
  have : Nonempty I := ⟨t (.id ℚ) ((mem_KF ..).mpr ⟨_,ClosureHom.id_galMap_apply _⟩)⟩
  have comp (i : I) : IsCompact i.val := by
    rcases i with ⟨_,L,_,_,e,mg,rfl⟩
    let U := ⋂ X, ⋂ (_ : Eligible X), {k : KF K e |
      (A.row e X).char ⟨g,mg⟩ = (B.row e X).char k}
    have c : IsClosed U :=
      isClosed_iInter fun X => isClosed_iInter fun x =>
        isClosed_eq continuous_const (b.continuous e x).continuous_char
    have eq : S e = Subtype.val '' U := by
      ext k
      simp only [Set.mem_image, U, Set.mem_iInter, Set.mem_ofPred]
      constructor
      · rintro ⟨mk,h⟩
        exact ⟨⟨_,mk⟩,h mg mk,rfl⟩
      · rintro ⟨⟨_,mk⟩,h,rfl⟩
        exact ⟨mk, fun _ _ => h⟩
    change IsCompact (S e)
    rw [eq]; exact c.isCompact.image continuous_subtype_val
  suffices h : (⋂ i : I, i.val).Nonempty by
    obtain ⟨k,hk⟩ := h
    exact ⟨k,fun e mg => Set.mem_iInter.mp hk (t e mg)⟩
  refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    ?_ ?_ comp (fun i => (comp i).isClosed)
  · rintro ⟨_,_,_,_,e,me,rfl⟩ ⟨_,_,_,_,f,mf,rfl⟩
    obtain ⟨_,_,_,d,hd⟩ := fieldTab (e.range ⊓ f.range)
      ((e.isOpen_range e.finite).inter (f.isOpen_range f.finite))
    have mg : g ∈ KF G d := by
      rw [mem_tab] at me mf ⊢
      rw [hd]
      exact ⟨me,mf⟩
    have sub {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) (h : d.range ≤ e.range) :
        S d ⊆ S e := fun _ hk =>
          ⟨(mem_tab ..).mpr (h ((mem_tab ..).mp hk.1)), hk.2.larger a b h mg hk.1⟩
    exact ⟨t d mg, sub _ (hd.le.trans inf_le_left), sub _ (hd.le.trans inf_le_right)⟩
  · rintro ⟨_,_,_,_,e,mg,rfl⟩
    obtain ⟨k,h⟩ := hear a b e ⟨_,mg⟩
    exact ⟨k,k.prop,fun _ _ => h⟩
