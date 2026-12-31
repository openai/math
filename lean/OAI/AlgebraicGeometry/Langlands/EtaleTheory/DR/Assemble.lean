module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.CenterAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Targets
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Reflect
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Stair
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Kun
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.FieldChange
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Connected
import OAI.NumberTheory.Langlands.StalkSmooth
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Separated

/-! # D API assembly -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG HTheory

variable {K : Type} [Field K] {X Y B E : Over (spec K)}

lemma restores {i : X ⟶ Y} {π : B ⟶ Y} {j : E ⟶ B} {p : E ⟶ X}
    (w : j ≫ π = p ≫ i) (t : Transfer i π j p) (l : Lifts j)
    (q : ∀ n, Function.Injective (pull full p n)) : Restores j p π := by
  have m (s) := t s (fun n y => by obtain ⟨x,e,_⟩ := l s n y; exact ⟨x,e⟩)
  constructor
  · intro n x y e
    have k (z) :
        pull full j n (pull full π n z) = pull full p n (pull full i n z) := by
      rw [← pull_comp,w,pull_comp]
    exact (m 0 n _ _ (k x)).unique ⟨rfl,rfl⟩ ⟨e.symm,q n (by rw [← k,← k,e])⟩
  · intro s n b x eq
    obtain ⟨y,⟨h,_⟩,_⟩ := m s n b x eq
    exact ⟨y,h⟩

open Forms in
lemma grade_base (n : ℕ) (hn : n ≠ 0) {x} (hx : x ∈ grade (.id K) n) : x = 0 := by
  induction x,hx using grade_induction with
  | sym a l h =>
    cases l with
    | nil => exact (hn h.symm).elim
    | cons z l =>
      rw [← D_sym, show D (.id K) z = 0 from D_const (.id K) z, zero_mul]
  | add => simp [*]

variable [Entree]

lemma point : (alg (basePt K)).Point := by
  refine ⟨connected_pt,fun n hn => ?_⟩
  have z : ∀ x : H full (basePt K) n, x = 0 := by
    intro x
    obtain ⟨y,rfl⟩ := (Entree.affine (X:=basePt K) full (IsAffine.spec _) n).2 x
    induction y using Cx.induction with
    | cls y hy =>
      have q : y = 0 :=
        read_inj (𝟙 (spec K)) (𝟙 _) ((grade_base n hn
          (read_graded (I:=full) (𝟙 (spec K)) (𝟙 _) y)).trans (map_zero _).symm)
      subst y; rw [Cx.cls_zero,map_zero]
      rfl
  exact ⟨fun x y => (z x).trans (z y).symm⟩

lemma basic [IsAlgClosed K] (F : First K) (s : Parts) : (theory F.chern).Basic where
  point := point
  connected h _ :=
    have := qc h
    have r : Reduced (spec K) := reduced_spec (aff K)
    connected (h.smooth.reduced r) h.proper.universallyClosed
  disjoint _ _ hf n := s hf full n
  kunneth {_ _ _ f g} h k _ sq :=
    have := qc h
    have := qc k
    kunneth f g (exterior_qi f g sq)
  pull_c h k f :=
    have := qc h
    have := qc k
    F.pull_chern f

lemma filt (F : First K) (s : Parts) : (theory F.chern).Filtered Fil where
  zero _ := Fil_zero _
  anti _ := Fil_anti _
  pull _ _ f := map_Fil (.id K) f.left (Over.w f)
  cup {_} _ {_ _ _ _ _} e {_ _} hx hy := cup_Fil _ e hx hy
  c _ _ := ⟨_,rfl⟩
  disjoint {_ _ X Y f} _ _ hf {n a x} h := by
    change H full X n at x
    apply (mem_Fil ..).mpr
    apply (s hf _ n).1
    funext i
    dsimp only
    rw [pull_lower,map_zero]
    exact (mem_Fil ..).mp (h i)
  kunneth {_ _ _ f g} h k _ sq {n p _} hz M pure := by
    have := qc h
    have := qc k
    refine filtered f g (exterior_qi f g sq) (fun z => z ∈ M) M.zero_mem (fun _ _ => M.add_mem)
      ?_ hz
    intro _ _ e l r w x y hx hy
    exact pure e (show min l p + (p-l) = p by omega) (Fil_anti _ _ (min_le_left ..) hx)
      (Fil_anti _ _ (by omega) hy)

public lemma encore [IsAlgClosed K] (s : Parts) (c : ProjQC) (m : Resolves)
    (dc : DiagonalCenter K)
    (F : First K) (p : F.Proj) (u : F.Support) :
    Encore F.chern := by
  have excision {d} {X Y : Over (spec K)} {l r : Y ⟶ X} {i : X ⟶ Y} (h : Diagonal d l r i) :
      ∃ ρ : Resolution d i, Universal ρ ∧ (theory F.chern).Excises ρ ∧
        (theory F.chern).Reflects Fil ρ.π := by
    obtain ⟨_,defines,center⟩ := dc h
    obtain ⟨ρ,_,reg,t⟩ := m h.spX h.spY center defines
    have := qc h.spX
    have := qc ρ.spB
    have := qc ρ.spE
    have := c K d
    have k : Lifts ρ.j := p.lifts ρ.j (ρ.π ≫ l) h.pos (L:=ρ.s.L.cls) (by
      rw [← Category.assoc, ρ.w, Category.assoc, h.left, Category.comp_id]
      exact ρ.pb)
    have r := restores ρ.w t k
      (GAlg.PowerBasis.injective h.pos (p.bundles ρ.p h.pos ρ.pb).1)
    refine ⟨ρ,reg,⟨⟨r.inj, fun {n} => r.desc 0 n⟩,
      u ρ.spB ρ.spE _ _ reg.dense ?_⟩,p.reflects ρ.j h.pos _ _ _ ρ.w ρ.pb r k⟩
    rw [ρ.ideal]
    exact ρ.defines.pull ρ.sq.flip
  refine ⟨?_, p.normalize, F.pull_chern, excision, ?_⟩
  · exact {
      basic := basic F s
      filtered := filt F s
      bundles {d _ _ f _} hd s h k :=
        have := qc s
        have := qc h
        have := c K d
        (p.bundles f hd k).1
      filteredBundles {d _ _ f _} hd s h k :=
        have := qc s
        have := qc h
        have := c K d
        (p.bundles f hd k).2
      excision h := by
        obtain ⟨ρ,_,e⟩ := excision h
        exact ⟨ρ,e⟩ }
  · intro d X Y I i x y g j
    obtain ⟨ρ,e,v,_⟩ := m x y g j
    exact ⟨ρ,v,e⟩

public theorem assemble (s : Parts) (c : ProjQC) (r : Resolves)
    (dc : ∀ (K : Type) [Field K] [IsAlgClosed K], DiagonalCenter K)
    (k : HasFirst) : API where
  laws K _ _ := by
    obtain ⟨F,h,u⟩ := k K
    exact ⟨_,(encore s c r (dc K) F h u).laws,h.normalize⟩
  line K _ := by
    obtain ⟨F,h,_⟩ := k K
    exact h.line
  bc {_ L _ _ _ X Y} h {f} sq n := by
    have := qc h
    have : QcSepScheme (basePt L).left := inferInstanceAs (QcSepScheme (spec L))
    exact bc_by_cross point (X:=X) (Y:=Y) ⟨f,sq.w⟩ (cross_qi _ _ sq) n

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
