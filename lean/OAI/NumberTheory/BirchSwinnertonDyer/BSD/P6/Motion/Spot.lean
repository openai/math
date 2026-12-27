module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Sums
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.LogRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionCoherence

/-! Equivariant operators via evaluation in the archimedean fiber. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory P3.Vol Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {P : Probe} [P.Saturated] {W : Ban ℝ P}
variable {I J K D : Type}

abbrev lampBase (u : I → ℝ) (S : Subalgebra ℝ (End W)) : Base W I :=
  { u := u, S := S }

/-- Equipped projective in hard exact precision. -/
structure Spot (G : EdgeKit W D) (u : I → ℝ) where
  S : Subalgebra ℝ (End W)
  X : (lampBase u S).Cat D
  α : (G.edge (lampBase u S)).Hom X X

set_option maxHeartbeats 30000

namespace Spot
variable {G : EdgeKit W D} {u : I → ℝ} {v : J → ℝ} {w : K → ℝ}
variable (T : Spot G u)

abbrev base := lampBase u T.S
abbrev arch := T.base.arch D
abbrev edge := G.edge T.base
abbrev obj (p : I × D) := (T.arch.eval p).obj T.X
abbrev Op := ∀ p, End (T.obj p)

def eval (f : End T.X) : T.Op := fun p => (T.arch.eval p).map f

/-- Equipped projective carries this operator equivariantly. -/
def Lit (a : T.Op) : Prop :=
  ∃ f : End T.X, T.eval f = a ∧ T.edge.Equivar f T.α T.α


lemma change (r : J → I) (hr : Poly v (u ∘ r)) :
    T.base.Change r (lampBase v T.S) := ⟨hr,le_rfl,by simp⟩

@[instance_reducible]
def pull (r : J → I) (hr : Poly v (u ∘ r)) : Spot G v where
  S := T.S
  X := ((T.change r hr).reindex D).functor.obj T.X
  α := (G.pull (T.change r hr)).edge T.α

lemma lit_eval (f : End T.X) :
    T.Lit (T.eval f) ↔ T.edge.Equivar f T.α T.α := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨g,e,h⟩
  exact T.arch.eval_ext (f := g) (g := f) (congrFun e) ▸ h

lemma lit_one : T.Lit (fun _ => 1) :=
  ⟨𝟙 _,funext fun p => (T.arch.eval p).map_id _,.id _ _⟩

lemma lit_zero : T.Lit (fun _ => 0) :=
  ⟨0,funext fun p => (T.arch.eval p).map_zero _ _,.zero _ _ _⟩

namespace Lit
variable {T} {a b : T.Op}

lemma add (ha : T.Lit a) (hb : T.Lit b) : T.Lit (fun p => a p + b p) := by
  obtain ⟨f,rfl,hf⟩ := ha
  obtain ⟨g,rfl,hg⟩ := hb
  exact ⟨f + g,funext fun p => (T.arch.eval p).map_add ..,hf.add hg⟩

lemma mul (ha : T.Lit a) (hb : T.Lit b) : T.Lit (fun p => a p * b p) := by
  obtain ⟨f,rfl,hf⟩ := ha
  obtain ⟨g,rfl,hg⟩ := hb
  exact ⟨f*g,funext fun p => (T.arch.eval p).map_comp g f,hg.comp hf⟩

lemma pull (ha : T.Lit a) (r : J → I) (hr : Poly v (u ∘ r)) :
    (T.pull r hr).Lit (fun p => a (row r p)) := by
  obtain ⟨f,rfl,hf⟩ := ha
  exact ⟨((T.change r hr).reindex D).functor.map f,rfl,(G.pull (T.change r hr)).square hf⟩

end Lit

lemma lit_pull_id (a : T.Op) :
    (T.pull (fun i => i) (.refl u)).Lit a ↔ T.Lit a := by
  have e : (T.pull (fun i => i) (.refl u)).α = T.α := G.pull_refl T.α
  rw [Lit,e]
  rfl

lemma lit_pull_pull (r : J → I) (hr : Poly v (u ∘ r)) (s : K → J) (hs : Poly w (v ∘ s))
    (a : ((T.pull r hr).pull s hs).Op) :
    ((T.pull r hr).pull s hs).Lit a ↔ (T.pull (r ∘ s) (hs.trans (hr.comp s))).Lit a := by
  have e : ((T.pull r hr).pull s hs).α = (T.pull (r ∘ s) (hs.trans (hr.comp s))).α :=
    G.pull_trans (T.change r hr) ((T.pull r hr).change s hs) T.α
  rw [Lit,e]
  rfl

abbrev sig (β : I → Type) := T.pull (Sigma.fst (β := β)) (.refl _)


section
variable (β : I → Type) [∀ i, Fintype (β i)]

lemma sig_isSum {f : End T.X} {g : End (T.sig β).X}
    (e : ∀ p, T.eval f p = ∑ j : β p.1, (T.sig β).eval g (⟨p.1,j⟩,p.2)) :
    T.base.IsSum β f g := by
  have h : sigmaSum β T.X.n T.X.n g.mat = f.mat := by
    funext p
    ext y x
    erw [sigmaSum,Matrix.sum_apply,T.arch.eval_entry p f]
    change _ = T.arch.inEval p T.X x ≫ T.eval f p ≫ T.arch.outEval p T.X y
    erw [e]
    erw [Preadditive.sum_comp,Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => (T.sig β).arch.eval_entry (⟨p.1,j⟩,p.2) g y x
  unfold Base.IsSum
  erw [h]
  exact .refl f.good

lemma lit_sum (hs : G.Sums) (hm : Moderate u (fun i => Fintype.card (β i)))
    {a : (T.sig β).Op} (ha : (T.sig β).Lit a) :
    T.Lit (fun p => ∑ j : β p.1, a (⟨p.1,j⟩,p.2)) := by
  obtain ⟨g,rfl,hg⟩ := ha
  let b : ∀ p : I × D, β p.1 → (T.obj p ⟶ T.obj p) :=
    fun p j => (T.sig β).eval g (⟨p.1,j⟩,p.2)
  have hw : Weight T.arch.u (fun _ => 0) (fun p => ∑ j, b p j) :=
    by
      apply ScaledWeight.sum (F := b) (hm.comp Prod.fst)
      exact ((T.sig β).arch.wt_eval g).reindex (fun x : Σ p : I × D, β p.1 => (⟨x.1.1,x.2⟩,x.1.2))
  have hb (p : I × D) : T.arch.Supported p (∑ j, b p j) :=
    (T.arch.supportedRing p T.X).sum_mem (f := fun j => b p j) (fun j _ =>
      (T.sig β).arch.supported_eval (⟨p.1,j⟩,p.2) g)
  obtain ⟨f,e⟩ := T.arch.eval_full _ hb hw
  exact ⟨f,funext e,hs.equivar (A := T.base) β hm (T.sig_isSum β (f := f) (g := g) e) hg⟩

end

lemma lit_scalar {c : I → ℝ} (hc : Moderate u c) :
    T.Lit (fun p => c p.1 • 1) := by
  have e (x : T.arch.exact.Cat) :
      ∃ f : x ⟶ x, ∀ p, (T.arch.eval p).map f = c p.1 • (T.arch.eval p).map (𝟙 x) :=
    T.arch.eval_full _
      (fun p => (T.arch.supported_eval p _).smul _ (T.S.smul_mem T.S.one_mem _))
      ((T.arch.wt_eval _).smul_moderate (hc.abs.comp Prod.fst))
  choose f ef using e
  have nat {x y} (g : x ⟶ y) : f x ≫ g = g ≫ f y :=
    T.arch.eval_ext fun p => by
      rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,ef,ef]
      rw [Linear.smul_comp,Linear.comp_smul]
      simp only [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  refine ⟨f T.X,funext (fun p => (ef _ p).trans (by rw [CategoryTheory.Functor.map_id]; rfl)),?_⟩
  obtain ⟨s,hs,g,m,he⟩ := G.generate_edge T.α
  rw [← he]
  refine T.edge.square_sandwich (nat g).symm (nat m).symm ?_
  refine G.std_equivar hs hs (f _).rep ?_
  rintro i x y
  refine ⟨if x = y then c i else 0,fun d => ?_⟩
  let X := T.base.free D hs
  change (f X).mat (i,d) x y = _
  erw [T.arch.eval_entry (i,d),ef,Linear.smul_comp,Linear.comp_smul,
    ← T.arch.eval_entry]
  erw [Proj.Hom.mat_id]
  change c i • (1 : Matrix (s i) (s i) (End W)) x y = _
  erw [Matrix.one_apply]
  by_cases h : x = y <;> simp [h,Algebra.algebraMap_eq_smul_one]

lemma Lit.smul {T : Spot G u} {a} (ha : T.Lit a)
    {c : I → ℝ} (hc : Moderate u c) :
    T.Lit (fun p => c p.1 • a p) := by
  simpa only [smul_mul_assoc,one_mul] using (T.lit_scalar hc).mul ha

/-- Approximation sufficient at hard precision. -/
lemma at_prec (A : Base W I) (r : T.base.Change (fun i => i) A)
    (h : A.strict = false) (f : End T.X) {a : T.Op} (ha : T.Lit a)
    (approx : Weight T.arch.u (fun p => -A.prec p.1)
      (fun p => (T.eval f p - a p : T.obj p ⟶ T.obj p))) :
    (G.edge A).Equivar ((r.reindex D).functor.map f)
      ((G.pull r).edge T.α) ((G.pull r).edge T.α) := by
  obtain ⟨g,rfl,hg⟩ := ha
  let re : T.base.Change (fun i => i) A.exact := ⟨r.poly,r.support,by simp⟩
  have he : (r.reindex D).functor.map f = (r.reindex D).functor.map g := by
    rw [← sub_eq_zero, ← CategoryTheory.Functor.map_sub]
    have hz := (A.arch D).toPrec_zero h ((re.reindex D).functor.map (f-g))
    apply hz.mpr
    change Weight _ _ (fun p => (T.arch.eval p).map (f - g))
    exact (approx.mono (r.poly.comp Prod.fst)).congr fun p => ((T.arch.eval p).map_sub (f := f) (g := g)).symm
  exact he ▸ (G.pull r).square hg

lemma at_pull_prec (A : Base W J) (r : J → I) (hr : T.base.Change r A)
    (h : A.strict = false) (f : End T.X) {a : ∀ p, End (T.obj (row r p))}
    (ha : (T.pull r hr.poly).Lit a)
    (approx : Weight (A.arch D).u (fun p => -A.prec p.1)
      (fun p => (T.eval f (row r p) - a p : T.obj (row r p) ⟶ T.obj (row r p)))) :
    (G.edge A).Equivar ((hr.reindex D).functor.map f)
      ((G.pull hr).edge T.α) ((G.pull hr).edge T.α) := by
  let s := T.change r hr.poly
  have t : (T.pull r hr.poly).base.Change (fun i => i) A :=
    ⟨.refl _,hr.support,by simp⟩
  have e := (T.pull r hr.poly).at_prec A t h ((s.reindex D).functor.map f) ha approx
  have q : (G.pull t).edge (T.pull r hr.poly).α = (G.pull hr).edge T.α :=
    G.pull_trans s t _
  rw [q] at e
  exact e


abbrev matrixRank (W : Ban ℝ P) : EdgeKit.RankFunc W :=
  fun {_ _} => Ban.evalMatRank (RingHom.id (End W))

lemma rank_diff (h : W.Finite) (p) (f g : End T.X) :
    matrixRank W (f.mat p - g.mat p) = Ban.arrowRank (T.eval f p - T.eval g p) := by
  rw [eval,eval]
  erw [← CategoryTheory.Functor.map_sub]
  rw [show f.mat p - g.mat p = (f - g).mat p by erw [Proj.Hom.mat_sub]; rfl]
  exact Ban.evalMatRank_matrix (RingHom.id (End W)) h ((T.arch.glance p).map (f-g))

abbrev zoom (u : I → ℝ) (x : I × ℕ) : ℝ := |u x.1| + x.2

lemma zoom_poly (u : I → ℝ) : Poly (zoom u) (u ∘ Prod.fst) :=
  (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)

abbrev enlarged := T.pull Prod.fst (zoom_poly u)

lemma of_rank (h : W.Finite) (ht : G.Thorough (matrixRank W)) (f : End T.X)
    {a : ∀ x : (I × ℕ) × D, End (T.obj (x.1.1,x.2))} (ha : T.enlarged.Lit a)
    (B : Growth) {c : ℝ} (hc : 0 < c)
    (err : ∀ i k d, Ban.arrowRank (T.eval f (i,d) - a ((i,k),d)) ≤
      Real.exp (B |u i| - c * k)) :
    T.edge.Equivar f T.α T.α := by
  obtain ⟨g,e,hg⟩ := ha
  let r := T.change Prod.fst (zoom_poly u)
  apply ht.equivar f _ r (.refl _) rfl rfl hg B hc
  intro i k d
  subst a
  exact (T.enlarged.rank_diff h ((i,k),d) ((r.reindex D).functor.map f) g).trans_le
    (err i k d)

end Spot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
