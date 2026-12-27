module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops

/-!
# Actual exponentials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
open CategoryTheory Log

variable {P : Probe.{0}} [P.Saturated] {W : Ban ℝ P} {I J : Type} (A : PMBase W I)
variable {X Y Z : A.arch.exact.Cat}


lemma repack_apply (a : Series X Y) (i) (y : Y.n i) (x : X.n i) (n : ℕ) :
    A.repack a i y x n = (a n).mat i y x := rfl

lemma repack_const (f : X ⟶ Y) :
    A.repack (Formal.const f) = staticMF f.mat := by
  ext i y x
  apply Formal.ext; intro n
  rw [repack_apply, staticMF_apply]
  cases n <;> rfl

lemma repack_comp (a : Series X Y) (b : Series Y Z) :
    A.repack (a ≫ b) = A.repack b * A.repack a := by
  classical
  ext i z x
  apply Formal.ext; intro n
  have sum {T : Type} (s : Finset T) (g : T → (X ⟶ Z)) :
      (∑ t ∈ s, g t).mat i z x = ∑ t ∈ s, (g t).mat i z x := by
    induction s using Finset.induction_on <;> simp_all
  rw [repack_apply, Formal.comp_apply, sum, MF.mul_apply, Matrix.mul_apply]
  erw [Formal.sum_apply]
  simp only [Proj.Hom.mat_comp, MF.mul_apply, Matrix.mul_apply, End.mul_def, Formal.comp_apply,
    repack_apply]
  rw [Finset.sum_comm]

lemma repack_id : A.repack (𝟙 (Formal.of X)) = (A.warm.obj X).e :=
  A.repack_const (𝟙 X)

/-- Exact formula on a constant. -/
lemma tracks_const (f : X ⟶ Y) :
    A.Tracks (Formal.const f) (A.warm.map f) :=
  ⟨A.static.mapRep (A.arch.fromExact.mapRep f.rep), (A.repack_const f).symm, rfl⟩

lemma tracked (a : Series X Y) (h : A.Good (A.repack a)) :
    ∃ f, A.Tracks a f := by
  let r : Proj.Rep (A.warm.obj X) (A.warm.obj Y) := {
    mat := A.repack a
    good := h
    right := by rw [← A.repack_id]; erw [← A.repack_comp, Category.id_comp]; exact .refl h
    left := by rw [← A.repack_id]; erw [← A.repack_comp, Category.comp_id]; exact .refl h
  }
  exact ⟨_, r, rfl, rfl⟩

variable {A} {a : Series X Y} {b : Series Y Z}
variable {f : A.warm.obj X ⟶ A.warm.obj Y} {g : A.warm.obj Y ⟶ A.warm.obj Z}

lemma Tracks.unique {f' : A.warm.obj X ⟶ A.warm.obj Y}
    (h : A.Tracks a f) (k : A.Tracks a f') : f = f' := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := k
  rw [show r = s from Proj.Rep.ext (hr.trans hs.symm)]

lemma Tracks.comp (h : A.Tracks a f) (k : A.Tracks b g) :
    A.Tracks (a ≫ b) (f ≫ g) := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := k
  refine ⟨r.comp s, ?_, (r.arrow_comp_arrow s).symm⟩
  rw [repack_comp, ← hr, ← hs]
  rfl

variable (A)

abbrev look (i : I) := Formal.map (A.arch.eval i)

/-- Checking exact series identities after evaluation. -/
lemma look_ext {a b : Series X Y}
    (h : ∀ i, (A.look i).map a = (A.look i).map b) : a = b :=
  Formal.ext (fun n ↦ A.arch.eval_ext (fun i ↦ congrArg (fun t => t n) (h i)))

lemma look_const (i) (f : X ⟶ Y) :
    (A.look i).map (Formal.const f) = Formal.const ((A.arch.eval i).map f) := by
  apply Formal.ext; intro n; cases n
  · rfl
  · exact Functor.map_zero (A.arch.eval i) X Y

lemma scale_exists (f : X ⟶ Y) (r : ℝ) :
    ∃ g : X ⟶ Y, ∀ i,
      (A.arch.eval i).map g = r • (A.arch.eval i).map f :=
  A.arch.eval_full _
    (fun i ↦ (A.arch.supported_eval i f).smul _
      ((A.S i).smul_mem (A.S i).one_mem _))
    ((A.arch.wt_eval f).smul_moderate (.const ..))

/-- Formal exponential on exact coefficients. -/
def expansion (u : End X) : Series X X :=
  fun n ↦ (A.scale_exists (u ^ n) ((-1)^n / n.factorial)).choose

lemma look_expansion (u : End X) (i) :
    (A.look i).map (A.expansion u) = Formal.Exp ((A.arch.eval i).map u) := by
  apply Formal.ext; intro n
  refine ((A.scale_exists (u ^ n) ((-1)^n / n.factorial)).choose_spec i).trans ?_
  exact congrArg (_ • ·) (map_pow ((A.arch.eval i).mapEnd X) u n)

private lemma exp_factorial {D : Type*} [Category* D] [Preadditive D] [Linear ℝ D]
    {X : D} (u : End X) (n : ℕ) :
    n.factorial • Formal.Exp u n = (-u) ^ n := by
  change n.factorial • (((-1 : ℝ)^n / n.factorial) • u^n) = (-u)^n
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ (by positivity)]
  rw [← smul_pow, neg_one_smul]

lemma expansion_factorial (u : End X) (n : ℕ) :
    n.factorial • A.expansion u n = (-u) ^ n := by
  apply A.arch.eval_ext; intro i
  rw [Functor.map_nsmul]
  refine Eq.trans ?_ (map_pow ((A.arch.eval i).mapEnd X) (-u) n).symm
  change n.factorial • (A.look i).map (A.expansion u) n =
    (show End _ from (A.arch.eval i).map (-u)) ^ n
  erw [look_expansion, Functor.map_neg]
  exact exp_factorial _ _

lemma expansion_unique (u : End X) (a : Series X X)
    (h : ∀ n, n.factorial • a n = (-u) ^ n) : a = A.expansion u := by
  apply Formal.ext; intro n
  apply A.arch.eval_ext; intro i
  apply smul_right_injective _ (show (n.factorial : ℝ) ≠ 0 by positivity)
  dsimp only
  erw [Nat.cast_smul_eq_nsmul ℝ, Nat.cast_smul_eq_nsmul ℝ,
    ← Functor.map_nsmul, ← Functor.map_nsmul, h, expansion_factorial]

lemma expansion_square {u : End X} {v : End Y} {p : X ⟶ Y} (h : u ≫ p = p ≫ v) :
    A.expansion u ≫ Formal.const p = Formal.const p ≫ A.expansion v := by
  apply A.look_ext; intro i
  rw [Functor.map_comp, look_expansion, look_const, Functor.map_comp,
    look_const, look_expansion]
  apply Formal.Exp_square
  rw [← Functor.map_comp, ← Functor.map_comp, h]

lemma expansion_zero :
    A.expansion (0 : End X) = 𝟙 _ := by
  apply A.look_ext; intro i
  erw [look_expansion, Functor.map_zero, Formal.Exp_zero]
  exact ((A.look i).map_id _).symm

lemma expansion_add {u v : End X} (h : u ≫ v = v ≫ u) :
    A.expansion u ≫ A.expansion v = A.expansion (u+v) := by
  apply A.look_ext; intro i
  rw [add_comm, Functor.map_comp, look_expansion, look_expansion, look_expansion]
  erw [Functor.map_add]
  symm
  apply Formal.Exp_add
  change (A.arch.eval i).map u ≫ _ = _
  rw [← Functor.map_comp, h, Functor.map_comp]
  rfl

variable {A}
namespace Exponential

variable {u : End X} {F : End (A.warm.obj X)}

lemma tracks (h : A.Exponential u F) : A.Tracks (A.expansion u) F := by
  obtain ⟨a,ha,h⟩ := h
  rwa [← A.expansion_unique u a ha]

lemma of_tracks (h : A.Tracks (A.expansion u) F) : A.Exponential u F :=
  ⟨_, A.expansion_factorial _, h⟩

lemma unique (h : A.Exponential u F) {G} (k : A.Exponential u G) :
    F = G :=
  h.tracks.unique k.tracks

lemma zero (A : PMBase W I) (X) :
    A.Exponential (0 : End X) (𝟙 _) := by
  apply of_tracks
  rw [A.expansion_zero, ← A.warm.map_id X]
  exact A.tracks_const _

lemma square {v : End Y} {G} (h : A.Exponential u F) (k : A.Exponential v G)
    (p : X ⟶ Y) (s : u ≫ p = p ≫ v) :
    F ≫ A.warm.map p = A.warm.map p ≫ G := by
  apply (h.tracks.comp (A.tracks_const p)).unique
  rw [A.expansion_square s]
  exact (A.tracks_const p).comp k.tracks

lemma comp {v : End X} {G} (h : A.Exponential u F) (k : A.Exponential v G)
    (s : u ≫ v = v ≫ u) : A.Exponential (u+v) (F ≫ G) := by
  apply of_tracks
  rw [← A.expansion_add s]
  exact h.tracks.comp k.tracks

lemma iso (h : A.Exponential u F) {v : End Y} (p : X ≅ Y) (s : u ≫ p.hom = p.hom ≫ v) :
    A.Exponential v (A.warm.map p.inv ≫ F ≫ A.warm.map p.hom) := by
  apply of_tracks
  have h' := (A.tracks_const p.inv).comp (h.tracks.comp (A.tracks_const p.hom))
  rwa [A.expansion_square s, ← Category.assoc, ← Formal.const_comp,
    p.inv_hom_id, Formal.const_id, Category.id_comp] at h'

end Exponential

variable (A)

private lemma wt_in (X : A.arch.exact.Cat) :
    Weight (fun p : Σ i, X.n i ↦ A.u p.1) (fun _ ↦ 0)
      (fun p ↦ A.arch.inEval p.1 X p.2) :=
  Ban.scaledWeight_evalIncl (X := fun i ↦ (A.arch.glance i).obj X)
    (ρ := RingHom.id (End W)) (w := fun _ => 0) X.size X.good.wt

private lemma wt_out (X : A.arch.exact.Cat) :
    Weight (fun p : Σ i, X.n i ↦ A.u p.1) (fun _ ↦ 0)
      (fun p ↦ A.arch.outEval p.1 X p.2) := by
  have h := (Ban.scaledWeight_evalProj_iff
    (X := fun i ↦ (A.arch.glance i).obj X)
    (ρ := RingHom.id (End W)) X.size).mp (A.arch.wt_eval (𝟙 X))
  exact h.congr (fun p ↦ by rw [CategoryTheory.Functor.map_id]; exact Category.id_comp _)

lemma repack_wt {l r w : I → ℝ}
    (h : PMWeight A.u l r w (fun i ↦ (A.look i).map a)) :
    PMMWeight A.u l r w (A.repack a) := by
  let K := Σ i, Y.n i × X.n i
  have h₁ := (PMWeight.const (wt_in A X)).reindex (fun p : K ↦ ⟨p.1,p.2.2⟩)
  have h₂ := h.reindex (fun p : K ↦ p.1)
  have h₃ := (PMWeight.const (wt_out A Y)).reindex (fun p : K ↦ ⟨p.1,p.2.1⟩)
  have t := h₁.comp (h₂.comp h₃)
  simp only [zero_add, add_zero] at t
  apply t.congr
  intro p
  apply Formal.ext; intro n
  rw [Formal.const_comp_apply, Formal.comp_const_apply, repack_apply]
  exact (A.arch.eval_entry p.1 (a n) _ _).symm

lemma exists_exponential (u : End X) {B : ℝ} (hB : 0 < B)
    (h : PMWeight A.u (fun i ↦ -B * A.neg i) (fun i ↦ B * A.pos i) (fun _ ↦ 0)
      (fun i ↦ Formal.Exp ((A.arch.eval i).map u))) :
    ∃ F, A.Exponential u F := by
  have g : A.Good (A.repack (A.expansion u)) :=
    ⟨X.size, X.size, fun i x y n ↦ (A.expansion u n).good.mem i x y,
      B, hB, A.repack_wt (h.congr (fun i ↦ (A.look_expansion u i).symm))⟩
  obtain ⟨F,t⟩ := A.tracked _ g
  exact ⟨F, .of_tracks t⟩

variable {A}

lemma Tracks.zero_of_wt (t : A.Tracks a f) {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (h : PMWeight A.u (fun i ↦ -B * A.neg i) (fun i ↦ B * A.pos i)
      (fun i ↦ -c * A.prec i) (fun i ↦ (A.look i).map a)) :
    f = 0 := by
  obtain ⟨r,hr,rfl⟩ := t
  apply (r.arrow_eq_iff 0).mpr
  unfold Control.Rel
  rw [Proj.Rep.zero_mat, sub_zero]
  refine ⟨r.good, c, hc, B, hB, ?_⟩
  rw [hr]
  exact A.repack_wt h

variable {B : PMBase W J}

/-- Preservation under passage to another PM rail, typically
reindexing or tensoring with exact coefficients. The components here
are taken in the orientation warm-then-go ← go-then-warm. -/
def PreservesExp (F : A.arch.exact.Cat ⥤ B.arch.exact.Cat)
    (G : A.Cat ⥤ B.Cat)
    (e : ∀ X, B.warm.obj (F.obj X) ≅ G.obj (A.warm.obj X)) : Prop :=
  ∀ {X} {u : End X} {p}, A.Exponential u p →
    B.Exponential (F.map u) ((e X).hom ≫ G.map p ≫ (e X).inv)

lemma preservesExp (F : A.arch.exact.Cat ⥤ B.arch.exact.Cat) [F.Additive]
    (G : A.Cat ⥤ B.Cat)
    (e : ∀ X, B.warm.obj (F.obj X) ≅ G.obj (A.warm.obj X))
    (h : ∀ {X} {a : Series X X} {p}, A.Tracks a p →
      B.Tracks ((Formal.map F).map a) ((e X).hom ≫ G.map p ≫ (e X).inv)) :
    PreservesExp F G e := by
  rintro X u p ⟨a,ha,k⟩
  refine ⟨_, ?_, h k⟩
  intro n
  rw [Formal.map_map_apply]
  erw [← F.map_nsmul, ha]
  refine (map_pow (F.mapEnd X) _ _).trans ?_
  exact congrArg (· ^ n) (F.map_neg (f := u))

lemma preservesExp_reindex {r : J → I}
    (f : Reindex A.arch.exact.ctrl r B.arch.exact.ctrl)
    (g : Reindex A.ctrl r B.ctrl) :
    PreservesExp f.functor g.functor (fun _ ↦ .refl _) := by
  apply preservesExp
  rintro X a p ⟨y,hy,rfl⟩
  change B.Tracks _ (𝟙 _ ≫ _ ≫ 𝟙 _)
  erw [Category.comp_id, Category.id_comp]
  refine ⟨g.mapRep y, ?_, (g.map_arrow y).symm⟩
  change y.mat.pull r = _
  rw [hy]; rfl

section Tensor

variable {D L : PMBase W I}
variable (k : Kronecker A.arch.exact.ctrl D.arch.exact.ctrl L.arch.exact.ctrl)
  (l : Kronecker A.ctrl D.ctrl L.ctrl)

def warmKron (X Y) :
    Proj.Relabel (L.warm.obj (k.obj X Y))
      (l.obj (A.warm.obj X) (D.warm.obj Y)) where
  e _ := Equiv.refl _
  natural i x y :=
    (map_mul (Formal.constRingHom W) (X.e i x.1 y.1) (Y.e i x.2 y.2)).symm

private lemma tracks_relabel {X Y} {a : Series (k.obj X Y) (k.obj X Y)}
    (r : Proj.Rep (l.obj (A.warm.obj X) (D.warm.obj Y))
      (l.obj (A.warm.obj X) (D.warm.obj Y)))
    (hr : r.mat = L.repack a) :
    L.Tracks a ((warmKron k l X Y).iso.hom ≫ r.arrow ≫ (warmKron k l X Y).iso.inv) := by
  have g : L.Good (L.repack a) := by rw [← hr]; exact r.good
  obtain ⟨_,s,hs,rfl⟩ := L.tracked _ g
  refine ⟨s, hs, ?_⟩
  rw [← Category.assoc, ← cancel_mono (warmKron k l X Y).iso.hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (warmKron k l X Y).square _ s r (by rw [hs,hr]; intros; rfl)

lemma preservesExp_right (Y : D.arch.exact.Cat) :
    PreservesExp (k.biAdd.right Y) (l.biAdd.right (D.warm.obj Y))
      (fun X ↦ (warmKron k l X Y).iso) := by
  apply preservesExp
  rintro X a p ⟨r,hr,rfl⟩
  change L.Tracks _ (_ ≫ l.map r.arrow (Proj.Rep.id _).arrow ≫ _)
  rw [l.map_arrow]
  apply tracks_relabel
  change r.mat.kron _ = _
  rw [hr]
  ext i x y; apply Formal.ext; intro n
  change (Formal.const (Y.e i x.2 y.2) ≫ A.repack a i x.1 y.1) n = _
  rw [Formal.const_comp_apply]; rfl

lemma preservesExp_left (X : A.arch.exact.Cat) :
    PreservesExp (k.biAdd.left X) (l.biAdd.left (A.warm.obj X))
      (fun Y ↦ (warmKron k l X Y).iso) := by
  apply preservesExp
  rintro Y a p ⟨r,hr,rfl⟩
  change L.Tracks _ (_ ≫ l.map (Proj.Rep.id _).arrow r.arrow ≫ _)
  rw [l.map_arrow]
  apply tracks_relabel
  change MF.kron _ r.mat = _
  rw [hr]
  ext i x y; apply Formal.ext; intro n
  change (D.repack a i x.2 y.2 ≫ Formal.const (X.e i x.1 y.1)) n = _
  rw [Formal.comp_const_apply]; rfl

end Tensor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
