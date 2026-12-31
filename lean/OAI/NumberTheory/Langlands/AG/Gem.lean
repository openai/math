module

public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.Accept.Chip
public import OAI.NumberTheory.Langlands.AG.Tangent.Dynamics
public import OAI.NumberTheory.Langlands.AG.Tangent.Family
import OAI.NumberTheory.Langlands.PerfModuleSmooth
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES

/-!
# Charge coupons through full flags
-/

@[expose] public section

noncomputable section

/-!
## Smooth resolutions
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

open _root_.CategoryTheory QC

variable {k : Type} [Field k] {X : Space k} [QP X]

omit [QP X] in
private lemma tensor_surj {M N : QC X} {f : M ⟶ N} (h : Surjective f) (P : QC X) :
    Surjective (tensorHom f (𝟙 P)) := by
  intro A x
  change Function.Surjective (TensorProduct.map (f.appL x)
    (QC.Hom.appL (𝟙 P) x))
  exact TensorProduct.map_surjective (h x) Function.surjective_id

lemma bundle_cover [AmpleAPI] {M : QC X} (m : M.IsFinite) :
    ∃ E : QC X, E.IsBundle ∧ ∃ f : E ⟶ M, Epi f := by
  obtain ⟨L,a⟩ := QP.exists_ample X
  obtain ⟨n,g⟩ := (a.eventually_generated m).exists
  let D := L.pow n
  obtain ⟨d,s,gen⟩ := g.finite (m.tensor D.isLine.isBundle.isFinite)
  have surj : Surjective (freeLift s) := (surjective_freeLift s).mpr gen
  let hit := tensorHom (freeLift s) (𝟙 D.dual.sheaf)
  have t : Surjective hit := tensor_surj surj _
  let e : (M.tensor D.sheaf).tensor D.dual.sheaf ≅ M :=
    tensorAssoc .. ≪≫ tensorIso (.refl _) (tensorComm .. ≪≫ D.evalIso) ≪≫ tensorRid M
  exact ⟨_,(free_fin_hasRank X d).isBundle.tensor D.dual.isLine.isBundle,hit ≫ e.hom,
    (t.comp (.of_isIso _)).epi⟩


open Space

private lemma smoothBlocks_aux [AmpleAPI]
    (level : ∀ c : Chart X, ℕ → ModuleCat.{0} c.A → Prop)
    (mono : ∀ c, Monotone (level c))
    (total : ∀ (c : Chart X) (M : ModuleCat c.A), Module.Finite c.A M ↔ ∃ n, level c n M)
    (zero : ∀ (c : Chart X) (M : ModuleCat c.A), level c 0 M ↔ FiniteProjective c.A M)
    (syz : ∀ (c : Chart X) n (M B N : ModuleCat c.A) (f : M ⟶ B) (g : B ⟶ N),
      SEPair f g → level c 0 B → level c (n+1) N → level c n M) :
    SmoothBlocks X := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ Chart.isOpen_range
    (fun (p : X.Pt) _ => Set.mem_iUnion.mpr (Chart.cover p))
  have joint : FpqcJoint (fun i : s => i.val.ι) := by
    apply ZarJoint.fpqc <| .of_open (fun _ => Chart.openImm _) ?_
    intro p
    obtain ⟨c,m,u⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
    exact ⟨⟨c,m⟩, by rw [Chart.range_ptMap]; exact u⟩
  let stage := fun n (M : QC X) => ∀ i : s, level i n (M.obj i.val.x)
  have stage₀ : stage 0 = IsBundle := by
    ext M
    constructor
    · intro h
      refine joint.isBundle ?_
      intro i A φ
      exact ((zero _ _).mp (h i)).baseChange (M.isBC φ rfl)
    · exact fun h i => (zero _ _).mpr (h _)
  refine ⟨⟨stage, fun _ _ le _ h i => mono _ le _ (h i), ?_,?_,?_,?_⟩,stage₀⟩
  · intro M
    constructor
    · intro h
      choose n hn using fun i : s => (total i (M.obj i.val.x)).mp (h.finite _)
      exact ⟨Finset.univ.sup n, fun i => mono _ (Finset.le_sup (Finset.mem_univ i)) _ (hn i)⟩
    · rintro ⟨n,hn⟩
      apply IsFinite.cohOn
      refine joint.isFinite ?_
      intro i A φ
      exact (M.isBC φ rfl).finite_ascent ((total _ _).mpr ⟨n,hn i⟩)
  · exact fun h m n => (m.finite.extension h n.finite).cohOn
  · intro M m
    rw [stage₀]
    exact bundle_cover m.finite
  · intro n M B N f g h b a i
    have := ev_leftExact i.val.isChart
    exact syz i n _ _ _ _ _ (h.map (ev i.val.x)) (b i) (a i)

lemma smoothBlocks [AmpleAPI] (hs : Smooth (toPt X)) : SmoothBlocks X := by
  refine smoothBlocks_aux (fun c n M => PerfLength c.A n M)
    (fun _ _ _ h _ v => PerfLength.mono v h)
    ?_ (fun _ _ => PerfLength.zero_iff) ?_
  · intro c M
    constructor
    · intro h
      have hm : Smooth (toPt X ≫ (ptIso k).hom) :=
        hs.comp ((OpenImm.of_isIso _).locally _)
      have : Algebra.Smooth k c.A := RingHom.smooth_algebraMap.mp (hm.onCharts _ c.isChart)
      have : IsNoetherianRing c.A := Algebra.FiniteType.isNoetherianRing k c.A
      have := Module.finitePresentation_of_finite c.A M
      exact RegCoh.of_smooth k M
    · rintro ⟨n,v⟩
      exact PerfLength.finite v
  · intro c n M B N f g h b u
    have s : ShortSeq f.hom g.hom := by
      obtain ⟨a,u',c'⟩ := (sePair_module_iff ..).mp h
      exact ⟨a,u',c'⟩
    exact PerfLength.syzygy s (PerfLength.zero_iff.mp b) u

end OAI.NumberTheory.Langlands.AG.Accept

/-!
## Moments of full peels
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

section
variable {A B : Type*} [CommRing A] [CommRing B] (k : ℕ)

def moment (F : Multiset A) : A := (F.map (· ^ k)).sum

@[simp] lemma moment_zero : moment k (0 : Multiset A) = 0 := by simp [moment]

@[simp] lemma moment_add (F G : Multiset A) :
    moment k (F+G) = moment k F + moment k G := by simp [moment]

@[simp] lemma moment_cons (x : A) (F : Multiset A) :
    moment k (x ::ₘ F) = x ^ k + moment k F := by simp [moment]

@[simp] lemma moment_singleton (x : A) : moment k ({x} : Multiset A) = x ^ k := by
  simp [moment]

lemma map_moment {H : Type*} [FunLike H A B] [RingHomClass H A B]
    (f : H) (F : Multiset A) :
    f (moment k F) = moment k (F.map f) := by
  induction F using Multiset.induction_on <;> simp [*]

lemma exchange {a b c d : A} (s : a+b = c+d) (p : a*b = c*d) :
    a^k + b^k = c^k + d^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa
  | more n h g =>
      have recu (x y : A) : x^(n+2) + y^(n+2) =
          (x+y)*(x^(n+1)+y^(n+1)) - (x*y)*(x^n+y^n) := by ring
      rw [recu a, recu c, s, p, h, g]

variable [Algebra ℝ A]


def score (F : Multiset A) : A :=
  ∑ i ∈ Finset.range k, (i.factorial : ℝ)⁻¹ • moment i F

lemma score_add (F G : Multiset A) :
    score k (F+G) = score k F + score k G := by
  simp only [score, moment_add, smul_add, Finset.sum_add_distrib]

lemma score_singleton (x : A) : score k ({x} : Multiset A) = burst k x := by
  simp only [score, moment_singleton, burst]

lemma score_eq {F G : Multiset A} (h : ∀ i, moment i F = moment i G) :
    score k F = score k G := by simp [score,h]

lemma map_burst [Algebra ℝ B] (f : A →ₐ[ℝ] B) (x : A) :
    f (burst k x) = burst k (f x) := by simp [burst]

end

open _root_.CategoryTheory QC

variable {k : Type} [Field k] {X : Space k}

lemma bShort [IsScheme X] {S : ShortComplex (QC X)} (s : S.ShortExact)
    (a : S.X₁.IsBundle) (b : S.X₃.IsBundle) : BShort S.f S.g := by
  have := s.mono_f
  have := s.epi_g
  obtain ⟨K,i,h⟩ := (surjective_of_epi S.g).exists_appSEPair b
  have := h.mono
  obtain ⟨u,hu⟩ := h.exists_lift _ S.zero
  obtain ⟨v,hv⟩ : ∃ v, v ≫ S.f = i := ⟨_,s.exact.lift_f _ h.zero⟩
  let e : K ≅ S.X₁ :=
    ⟨v,u,by rw [← cancel_mono i, Category.assoc, hu, hv, Category.id_comp],
      by rw [← cancel_mono S.f, Category.assoc, hv, hu, Category.id_comp]⟩
  exact (h.of_iso e (.refl _) (.refl _) (by simpa) (by simp)).bShort a b

end OAI.NumberTheory.Langlands.AG.Accept

namespace OAI.NumberTheory.Langlands.AG.Tangent

/-!
Specialization of `Growth` to full peels: no hidden exchange needed,
and compare any power sums rather than a complete homogeneous sum.
We can refine preserving any non-vanishing, so compare two scores directly.
-/

open Accept State

universe u v

variable {P : State.{u,v} → Prop} {X Y : State.{u,v}}
  {V L Q A : X.Vec} {F G : Multiset X.R} {b : Bool}

def State.Full (X : State) (V : X.Vec) (F : Multiset X.R) : Prop :=
  X.Peel V F ∧ X.rank V = F.card

namespace State.Full

lemma nil (h : X.rank V = 0) : X.Full V 0 := ⟨.nil _, by simpa⟩

lemma cons (hl : X.rank L = 1) (hs : X.Seq b L Q V) (h : X.Full Q F) :
    X.Full V (X.charge L ::ₘ F) :=
  ⟨.cons hl hs h.1, by rw [← X.ranks hs, hl, Multiset.card_cons, h.2, add_comm]⟩

lemma singleton (hl : X.rank L = 1) : X.Full L {X.charge L} := by
  obtain ⟨O,ho,s⟩ := X.seq_zero false L
  simpa using cons hl s (nil ho)

lemma add (h : X.Full A F) (g : X.Full Q G) (s : X.Seq b A Q V) :
    X.Full V (F+G) :=
  ⟨Peel.add_full s h.1 g.1 g.2.symm, by rw [← X.ranks s, Multiset.card_add, h.2, g.2]⟩

lemma map (h : X.Full V F) (i : X.Map Y) :
    Y.Full (i.v V) (F.map i.r) :=
  ⟨h.1.map i, by rw [i.rank, Multiset.card_map, h.2]⟩

lemma head (h : X.Full V F) (hv : 0 < X.rank V) (b) :
    ∃ L Q G, X.Seq b L Q V ∧ X.rank L = 1 ∧ X.Full Q G ∧ F = X.charge L ::ₘ G := by
  have hc := h.2
  rcases h.1.head hv b with ⟨A,T,G,s,ha,rfl,hg⟩|⟨A,T,s,ha,hc',_⟩
  · rw [← X.ranks s, Multiset.card_cons] at hc
    exact ⟨_,_,_,s,ha,⟨hg,by omega⟩,rfl⟩
  · have := X.ranks s
    omega

end State.Full

namespace Detects

variable (d : Detects P)
include d

private lemma swish (hx : P X) (k : ℕ) {S M B : X.Vec}
    (s : X.Seq b A S M) (t : X.Seq b L B M)
    (ha : X.rank A = 1) (hs : X.rank S = 1) (hl : X.rank L = 1) :
    X.charge A ^ k + X.charge S ^ k = X.charge L ^ k + X.charge B ^ k := by
  have he := X.det s t ha hs hl
  have hv : (X.charge S - X.charge L) * (X.charge A - X.charge L) = 0 := by
    refine d.append hx s ⟨_, t⟩ hl hs fun Y _ i hf => ?_
    rw [map_sub, i.charge, i.charge, hf.eq_of_rank (by rw [i.rank, i.rank, hl, ha]), sub_self]
  exact Accept.exchange k he (by linear_combination hv + X.charge L * he)

lemma realign (hx : P X) {z : X.R} (hz : z ≠ 0)
    (h : X.Full V F) (hl : X.rank L = 1) (s : X.Seq b L Q V) :
    ∃ Y, P Y ∧ ∃ i : X.Map Y, i.r z ≠ 0 ∧ ∃ G, Y.Full (i.v Q) G ∧
      ∀ k, i.r (moment k F) = Y.charge (i.v L) ^ k + moment k G := by
  induction hv : X.rank V generalizing X with
  | zero => have := X.ranks s; omega
  | succ n ih =>
    obtain ⟨A,T,F,t,ha,hf,rfl⟩ := h.head (by omega) b
    obtain ⟨Y,hy,i,hi,c⟩ := d.compare hx t s hl hz
    have ai := (i.rank _).trans ha
    have li := (i.rank _).trans hl
    rcases c with ⟨B,u,w⟩|⟨S,R,M,B,hs,st,_,u,v,w⟩
    · refine ⟨_,hy,i,hi, F.map i.r, ?_, ?_⟩
      · have hb : Y.rank B = 0 := by have := Y.ranks u; omega
        rw [← Y.eq_of_zero (Y.swap w) hb]
        exact hf.map i
      · intro k
        rw [moment_cons, map_add, map_pow, map_moment, i.charge,
          u.eq_of_rank (li.trans ai.symm)]
    · obtain ⟨Z,hZ,j,hj,G,hg,r⟩ :=
        ih hy hi (hf.map i) hs st (by rw [i.rank]; have := X.ranks t; omega)
      have hb : Y.rank B = 1 := by
        have := Y.ranks u
        have := Y.ranks v
        omega
      refine ⟨_, hZ, i.more j, hj, _, Full.cons ((j.rank _).trans hb) (j.seq w) hg, ?_⟩
      intro k
      have e := congrArg j.r (swish d hy k u v ai hs li)
      simp only [map_add, map_pow, j.charge] at e
      change j.r (i.r _) = Z.charge (j.v _) ^ k + _
      rw [moment_cons, map_add, map_pow, i.charge, map_moment,
        map_add, map_pow, j.charge, r, ← add_assoc, e, moment_cons, add_assoc]

lemma unanimous (hx : P X) (h : X.Full V F) (g : X.Full V G) (k : ℕ) :
    moment k F = moment k G := by
  induction hv : X.rank V generalizing X with
  | zero => rw [h.1.zero_of_rank hv, g.1.zero_of_rank hv]
  | succ n ih =>
    obtain ⟨L,Q,G,s,hl,hg,rfl⟩ := g.head (by omega) false
    rw [← sub_eq_zero]
    by_contra hz
    obtain ⟨Y,hy,i,hi,T,ht,r⟩ := d.realign hx hz h hl s
    apply hi
    rw [map_sub, r, moment_cons, map_add, map_pow, i.charge, map_moment,
      ih hy ht (hg.map i) (by rw [i.rank]; have := X.ranks s; omega), sub_self]

end OAI.NumberTheory.Langlands.AG.Tangent.Detects

/-!
## Flagging preserves non-vanishing
-/

namespace OAI.NumberTheory.Langlands.AG.Accept

open _root_.CategoryTheory Tangent

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
  {M : Span G} {N : Span H} {O : Span I}
variable (d : Dynamics k)

/-- Bag of charges on a full measured filtration of an equivariant sheaf. -/
def Bag (M : Span G) (V : EQC G) (F : Multiset (Charge M)) : Prop :=
  ∃ (r : ℕ) (h : V.val.HasRank r) (m : d.det (Bundle.vec ⟨V,r,h⟩) ∈ M),
    (d.state M).Full ⟨_,m⟩ F

namespace Bag

variable {V U W : EQC G}

lemma nil (h : V.val.HasRank 0) : Bag d M V 0 := by
  let v := Bundle.vec ⟨V,0,h⟩
  obtain ⟨O',_,s⟩ := Vec.seq_zero false v
  obtain rfl : O' = v := s.swap.eq rfl
  have m : d.det v ∈ M := by
    rw [show d.det v = 0 by simpa using d.det_seq s]
    exact M.zero_mem
  exact ⟨0,h,m,.nil rfl⟩

lemma single (L : ELine G) (h : wt L ∈ M) :
    Bag d M L.sheaf {line L h} := by
  have m : d.det (Vec.ofLine L) ∈ M := by rw [d.det_line]; exact h
  refine ⟨1,L.isLine,m, ?_⟩
  rw [← d.charge_line L h m]
  exact State.Full.singleton rfl

variable {d} {F D : Multiset (Charge M)}


lemma pull (h : Bag d M V F) (i : Tangent.Test M N) :
    Bag d N ((EQC.pull i.g).obj V) (F.map i.change) := by
  obtain ⟨r,v,m,f⟩ := h
  exact ⟨r, v.pull i.f, d.mem_pull i m, f.map (d.map i)⟩

lemma plus (h : Bag d M U F) (b : Bag d M W D)
    {i : U ⟶ V} {p : V ⟶ W} (s : EQC.BShort i p) :
    Bag d M V (F+D) := by
  obtain ⟨r,u,m,f⟩ := h
  obtain ⟨t,w,n,g⟩ := b
  have v : V.val.HasRank (r+t) := (s.mid.hasRank_iff _).mpr fun x => by
    rw [s.hom.fiberRank, u.fiberRank, w.fiberRank]
  have a : Vec.Seq false (Bundle.vec ⟨U,r,u⟩) (Bundle.vec ⟨W,t,w⟩) (Bundle.vec ⟨V,_,v⟩) :=
    Vec.SES.vec rfl s
  exact ⟨_,v,d.mem_seq a m n, f.add (b:=false) g a⟩

lemma equal (h : Bag d M V F) (b : Bag d M W D) (e : V ≅ W) (l : ℕ) :
    score l F = score l D := by
  cases isEmpty_or_nonempty X.Pt with
  | inl ht => rw [charge_empty ht (score l F), charge_empty ht (score l D)]
  | inr ht =>
    obtain ⟨r,v,m,f⟩ := h
    obtain ⟨t,w,n,g⟩ := b
    obtain ⟨x⟩ := ht
    have rt : r = t := by
      rw [← v.fiberRank x, ← w.fiberRank x]
      exact QC.fiberRank_iso ((EQC.forget G).mapIso e) x
    have eq : (⟨_,m⟩ : d.Measured M) = ⟨_,n⟩ :=
      Subtype.ext (vec_eq.mpr ⟨rt,⟨e⟩⟩)
    rw [eq] at f
    exact score_eq l (d.detects.unanimous (d.here M) f g)

end Bag

lemma change_id (z : Charge M) : (Tangent.Test.identity M).change z = z := by
  obtain ⟨a,rfl⟩ := cls_surjective z
  simp

lemma change_comp (i : Tangent.Test M N) (j : Tangent.Test N O) (z : Charge M) :
    (i.comp j).change z = j.change (i.change z) := by
  obtain ⟨a,rfl⟩ := cls_surjective z
  simp

lemma Spots.flag {V : EQC G} (b : V.val.IsBundle) {n} (v : Spots M V n)
    {z : Charge M} (hz : z ≠ 0) :
    ∃ (Y : Space k) (H : GD Y) (N : Span H) (i : Tangent.Test M N),
      i.change z ≠ 0 ∧ ∃ F, Bag d N ((EQC.pull i.g).obj V) F := by
  induction n generalizing X with
  | zero => exact ⟨_,_,_,.identity M,by rwa [change_id],_,Bag.nil d (v.rank_zero.pull _)⟩
  | succ n ih =>
    obtain ⟨L,l,p,next⟩ := v.next
    obtain ⟨Y,H,N,i,_,im,hi⟩ := detect L l p b hz
    have b' : ((EQC.pull i.g).obj V).val.IsBundle := b.pull _
    rcases im with e|⟨_,K,u,w,m,s,e⟩
    · obtain ⟨Z,I,O,j,hj,F,f⟩ := ih b'
        (next i (𝟙 _) (by rwa [Category.id_comp]) (fun _ => Function.injective_id)) hi
      exact ⟨_,_,_,i.comp j,by rwa [change_comp],F,f⟩
    · obtain ⟨U,a,h⟩ := EQC.exists_kernel s b' K.isLine.isBundle
      have a' : a ≫ (EQC.pull i.g).map p = 0 := by
        rw [e, ← Category.assoc, h.zero]
        simp
      obtain ⟨Z,I,O,j,hj,F,f⟩ := ih h.left (next i a a' h.injective) hi
      exact ⟨_,_,_,i.comp j,by rwa [change_comp],_,
        f.plus ((Bag.single d K m).pull j) (h.pull j.g)⟩

open Classical in
def payout (l : ℕ) (M : Span G) (V : EQC G) : Charge M :=
  if h : ∃ F, Bag d M V F then score l h.choose else 0

lemma Bag.payout_eq {V W : EQC G} {F} (b : Bag d M W F) (w : ∃ E, Bag d M V E)
    (e : V ≅ W) (l : ℕ) : payout d l M V = score l F := by
  rw [payout, dite_eq_left w]
  exact w.choose_spec.equal b e l

lemma pay {V : EQC G} {F} (b : Bag d M V F) (l) :
    payout d l M V = score l F :=
  Bag.payout_eq d b ⟨_,b⟩ (.refl _) _

def ticket [IsScheme X] (l : ℕ) {D : Span (GD.discrete X)} (i : Tangent.Test D N) :
    Coupon QC.IsBundle (Bills (cls D) l) where
  E := Charge N
  read := i.change.toLinearMap
  cover V := ∃ F, Bag d N ((EQC.pull i.g).obj V.mute) F
  wt V := payout d l N ((EQC.pull i.g).obj V.mute)
  additive := by
    constructor
    · rintro V W ⟨_,v⟩ ⟨_,F,b⟩ e
      have e' : V.mute ≅ W.mute := (EQC.fromMute X).mapIso e
      exact (Bag.payout_eq d b v ((EQC.pull i.g).mapIso e') l).trans (pay d b l).symm
    · rintro S s ⟨u,F,h⟩ _ ⟨w,E,b⟩
      have a : EQC.BShort ((EQC.fromMute X).map S.f) ((EQC.fromMute X).map S.g) :=
        bShort s u w
      have c : Bag d N ((EQC.pull i.g).obj S.X₂.mute) (F+E) := h.plus b (a.pull i.g)
      rw [pay d h, pay d b, pay d c, score_add]
  pay := by
    rintro _ _ ⟨L,m⟩
    change payout d l N _ = i.change _
    have b := Bag.single d (L.quiet.pull i.g) (i.measured m)
    rw [map_burst, cls_charLine, Tangent.Test.change_line, ← score_singleton]
    exact pay d b l

include d in
lemma Spacious.deals [AmpleAPI] [QP X] {β : Type} {L : β → QC.Line X} (s : Spacious L) (l) :
    Deals QC.IsBundle (Bills (cls (gauge L)) l) := by
  intro r z hz
  suffices ∃ (Y : Space k) (H : GD Y) (N : Span H) (i : Tangent.Test (gauge L) N),
      i.change z ≠ 0 ∧ ∀ V ∈ r, V.IsBundle → ∃ F, Bag d N ((EQC.pull i.g).obj V.mute) F by
    obtain ⟨_,_,_,i,a,b⟩ := this
    exact ⟨ticket d l i,a,b⟩
  induction r with
  | nil => exact ⟨_,_,_,.identity _,by rwa [change_id], by simp⟩
  | cons V r ih =>
    obtain ⟨Y,H,N,i,hi,h⟩ := ih
    by_cases b : V.IsBundle
    · obtain ⟨n,t⟩ := s.spots b
      have b' : ((EQC.pull i.g).obj V.mute).val.IsBundle := b.pull _
      obtain ⟨Z,I,O,j,hj,F,f⟩ := (t.pull i).flag d b' hi
      refine ⟨_,_,_,i.comp j,by rwa [change_comp],?_⟩
      intro W w m
      rcases List.mem_cons.mp w with rfl|w
      · exact ⟨_,f⟩
      · obtain ⟨E,g⟩ := h W w m
        exact ⟨_,g.pull j⟩
    · refine ⟨Y,H,N,i,hi,?_⟩
      intro W w m
      rcases List.mem_cons.mp w with rfl|w
      · exact (b m).elim
      · exact h W w m

end OAI.NumberTheory.Langlands.AG.Accept

namespace OAI.NumberTheory.Langlands.AG.Accept

open Tangent Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [AmpleAPI] [GComparison k] [ChernAPI k]

lemma gem (d : Dynamics k)
    (exp : ∀ (X : Space k) [QP X] [Good X], Exposes X) : API k where
  accept {X} _ _ sm {_ _} s :=
    deals_relation (smoothBlocks sm) (exp X) (cls _) (fun _ => cls_eq_zero.mp) (s.deals d)

end OAI.NumberTheory.Langlands.AG.Accept
