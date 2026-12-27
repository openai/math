module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Calm.Legal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mu
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Forge.Sound

/-!
# Pilot on ribbon tides

The step for `[q,r)` inherits the integral berth. Its AQ reading
is fixed by killing the image of negative twist and respecting
Berth/step increase. At higher cutoff this is the Mayer–Vietoris
property (`Forge.Sound.mv`).
-/

/-!
# Abstract cutoff reading by a twist

Let `T` be a regular tide and `B` an integral berth (or any berth)
computing its step `[q,r)`. Suppose we have a second tide `M` and
a twist map `μ : M ⟶ T` such that:

* `μ_r` factors through cutoff `q`.
* The joint square of `μ` and any cutoff increase `r → t` is a
  pushout at common sufficiently high pole (high for the four corners).

Then the berth quotient extends uniquely to a Form killing `μ`
and vanishing at cutoff `q`. It represents such Forms in the sense
of `Marked.represents`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Tide

open _root_.CategoryTheory CategoryTheory Wide

variable {V : Type} [Nontrivial V]
  {C : Type*} [Category* C] [Preadditive C]
  {T M N : Tide V C} {K L : C} {q r : ℝ}

section Forms

def Form.Empty (R : T.Form K) : Prop :=
  ∀ t {a} (ha : (T.X t).High a), R.atE t ha = 0

def Form.Blind (q : ℝ) (μ : M ⟶ T) (R : T.Form K) : Prop :=
  (∀ {a} (ha : (T.X q).High a), R.atE q ha = 0) ∧ (R.pre μ).Empty

namespace Form

variable {μ : M ⟶ T} {R : T.Form K}

lemma Blind.post (h : R.Blind q μ) (f : K ⟶ L) : (R.post f).Blind q μ := by
  constructor
  · intro a ha; rw [post_atE, h.1 ha, Limits.zero_comp]
  · rw [← pre_post]
    intro t a ha; rw [post_atE, h.2 _ ha, Limits.zero_comp]

lemma Blind.lo (h : R.Blind q μ) {p} (hp : p ≤ q) {a} (ha : (T.X p).High a) :
    R.atE p ha = 0 := by
  obtain ⟨b,hb,ab⟩ := (T.X q).exists_high_ge a
  rw [← R.inc_atE p ha ab, ← R.alpha_atE hp (ha.mono ab) hb,
    h.1 hb, Limits.comp_zero, Limits.comp_zero]

@[reassoc]
lemma Blind.kill (h : R.Blind q μ) (t) {a b} (ha : (M.X t).High a)
    (hb : (T.X t).High b) (allow : (μ.app t).Allows a b) :
    (μ.app t).onE ha hb allow ≫ R.atE t hb = 0 :=
  (R.onE_atE μ t ha hb allow).trans (h.2 t ha)

lemma Blind.pre {U : Tide V C} (h : R.Blind q μ) {p} (hp : p ≤ q) (f : U ⟶ T)
    (ν : N ⟶ U) (sq : ∀ t, ∃ g, ν.app t ≫ f.app t = g ≫ μ.app t) :
    (R.pre f).Blind p ν := by
  constructor
  · intro a ha
    obtain ⟨b,hb,ab,_⟩ := (f.app p).both_high (f.app p) a
    rw [← R.onE_atE f p ha hb ab, h.lo hp hb, Limits.comp_zero]
  · rw [pre_pre]
    intro t a ha
    obtain ⟨g,e⟩ := sq t
    have eg : (ν ≫ f).app t = _ := e
    obtain ⟨b,hb,ab,_⟩ := g.both_high g a
    obtain ⟨c,hc,bc,_⟩ := (μ.app t).both_high (μ.app t) b
    rw [← R.onE_atE (ν ≫ f) t ha hc (by rw [eg]; exact ab.comp bc),
      Wide.Hom.congr_onE eg, ← Wide.Hom.onE_onE ha hb hc ab bc,
      Category.assoc, h.kill, Limits.comp_zero]

lemma Blind.of_factor (h : R.Blind q μ) {p} (hp : p ≤ q) {ν : N ⟶ T}
    {s : N ⟶ M} (e : s ≫ μ = ν) : R.Blind p ν := by
  subst ν
  rw [← R.pre_id]
  exact h.pre hp _ _ (fun t => ⟨s.app t, Category.comp_id _⟩)

end Form

/-- Characterization universal among Forms blind to `μ`. -/
structure Marked (q : ℝ) (μ : M ⟶ T) (R : T.Form K) : Prop where
  blind : R.Blind q μ
  represents {L : C} {S : T.Form L} : S.Blind q μ → ∃ f, R.post f = S

end Forms

/-! ## Construction of a marked reading -/

structure Twisting (h : q ≤ r) (μ : M ⟶ T) : Prop where
  regular : T.Regular
  fits (t) : (μ.app t).Fits 1
  factors {a} (mq : (M.X r).High a)
      (hq : (T.X q).High a) (hr : (T.X r).High a) :
    ∃ f, f ≫ T.alpha h hq hr = (μ.app r).onE mq hr ((fits r).refl _)
  square {t} (k : r ≤ t) {a}
      (mr : (M.X r).High a) (mt : (M.X t).High a)
      (hr : (T.X r).High a) (ht : (T.X t).High a) :
    IsPushout ((μ.app r).onE mr hr ((fits r).refl _)) (M.alpha k mr mt)
      (T.alpha k hr ht) ((μ.app t).onE mt ht ((fits t).refl _))

namespace Twisting

noncomputable section

structure Post (T : Tide V C) where
  t : ℝ
  a : Pole V
  ht : (T.X t).High a

namespace Post
instance : Preorder (Post T) := Preorder.lift fun i => (i.t, i.a)

abbrev obj (i : Post T) := (T.X i.t).E i.a

def walk {i j : Post T} (hij : i ≤ j) : i.obj ⟶ j.obj :=
  (T.X i.t).inc i.ht hij.2 ≫ T.alpha hij.1 (i.ht.mono hij.2) j.ht

@[simp]
lemma walk_refl (i : Post T) : walk (le_refl i) = 𝟙 _ := by simp [walk]

@[reassoc]
lemma walk_trans {i j k : Post T} (hij : i ≤ j) (hjk : j ≤ k) :
    walk hij ≫ walk hjk = walk (hij.trans hjk) := by
  unfold walk
  rw [Category.assoc, ← T.inc_alpha_assoc, T.alpha_alpha, ← Category.assoc, (T.X i.t).inc_inc]

@[reassoc]
lemma walk_form {i j : Post T} (hij : i ≤ j) (R : T.Form K) :
    walk hij ≫ R.atE _ j.ht = R.atE _ i.ht := by
  simp [walk]

end Post
open Post

variable {h : q ≤ r} {μ : M ⟶ T} (tw : Twisting h μ) (B : T.Berth h)

abbrev start : Post T := ⟨r, B.pole, B.hr⟩

structure Room (M : Tide V C) (i : Post T) : Prop where
  le : start B ≤ i
  mr : (M.X r).High i.a
  mt : (M.X i.t).High i.a

lemma exists_room (M : Tide V C) (i j : Post T) :
    ∃ k, i ≤ k ∧ j ≤ k ∧ Room B M k := by
  obtain ⟨t,it,jt⟩ := exists_ge_ge i.t j.t
  obtain ⟨s,ts,rs⟩ := exists_ge_ge t r
  obtain ⟨a,ia,ja⟩ := exists_ge_ge i.a j.a
  obtain ⟨b,ab,pb⟩ := exists_ge_ge a B.pole
  obtain ⟨c,mr,bc⟩ := (M.X r).exists_high_ge b
  obtain ⟨d,ms,cd⟩ := (M.X s).exists_high_ge c
  obtain ⟨e,ht,de⟩ := (T.X s).exists_high_ge d
  have ce := cd.trans de
  have be := bc.trans ce
  have ae := ab.trans be
  exact ⟨⟨s,e,ht⟩,⟨it.trans ts,ia.trans ae⟩,⟨jt.trans ts,ja.trans ae⟩,
    ⟨rs,pb.trans be⟩,mr.mono ce,ms.mono de⟩

variable {B} {i j : Post T}

lemma Room.hq (r : Room B M i) : (T.X q).High i.a := B.hq.mono r.le.2

lemma Room.hr (r' : Room B M i) : (T.X r).High i.a := B.hr.mono r'.le.2

/-- Characterization at roomy posts: annihilates μ, annihilates q,
and pulls back to a prescribed action at r on the anchor pole. -/
structure Local (f : (T.X r).E B.pole ⟶ K) (R : Room B M i) (x : i.obj ⟶ K) : Prop where
  kill : (μ.app i.t).onE R.mt i.ht ((tw.fits i.t).refl _) ≫ x = 0
  lo : T.alpha (h.trans R.le.1) R.hq i.ht ≫ x = 0
  eq : walk R.le ≫ x = f

lemma local_exists (f : (T.X r).E B.pole ⟶ K)
    (hf : T.alpha h B.hq B.hr ≫ f = 0) (R : Room B M i) :
    ∃ x, tw.Local f R x := by
  let e := Regular.excess tw.regular h B.hq B.hr R.le.2
  have he : T.alpha h R.hq R.hr ≫ e.q ≫ f = 0 := by
    rw [e.back_assoc, hf, Limits.comp_zero]
  let s := tw.square R.le.1 R.mr R.mt R.hr i.ht
  obtain ⟨g,hg⟩ := tw.factors R.mr R.hq R.hr
  refine ⟨s.desc (e.q ≫ f) 0 (by
    rw [← hg, Category.assoc, he, Limits.comp_zero, Limits.comp_zero]), ?_, ?_, ?_⟩
  · rw [s.inr_desc]
  · rw [← T.alpha_alpha h R.le.1 R.hq R.hr i.ht, Category.assoc, s.inl_desc, he]
  · rw [walk, Category.assoc, s.inl_desc, e.j_q_assoc]

variable {tw} {f : (T.X r).E B.pole ⟶ K}

lemma Local.uniq {R : Room B M i} {x y : i.obj ⟶ K}
    (hx : tw.Local f R x) (hy : tw.Local f R y) : x = y := by
  apply (tw.square R.le.1 R.mr R.mt R.hr i.ht).hom_ext
  · refine (Regular.excess tw.regular h B.hq B.hr R.le.2).detect ?_ ?_ ?_
    · rw [T.alpha_alpha_assoc, hx.lo]
    · rw [T.alpha_alpha_assoc, hy.lo]
    · rw [← Category.assoc, ← Category.assoc _ _ y]
      exact hx.eq.trans hy.eq.symm
  · exact hx.kill.trans hy.kill.symm

lemma Local.compat (rij : i ≤ j)
    {S : Room B M j} {y : j.obj ⟶ K} (hy : tw.Local f S y) (R : Room B M i) :
    tw.Local f R (walk rij ≫ y) where
  eq := by rw [walk_trans_assoc, hy.eq]
  lo := by
    rw [walk, Category.assoc,
      ← T.inc_alpha_assoc _ R.hq _ rij.2, T.alpha_alpha_assoc, hy.lo, Limits.comp_zero]
  kill := by
    rw [walk, Category.assoc, Wide.Hom.onE_inc_assoc,
      ← Wide.Hom.inc_onE_assoc _ _ rij.2 _ ((tw.fits i.t).refl _),
      ← μ.alpha_onE_assoc rij.1 (R.mt.mono rij.2) S.mt _ _ _ ((tw.fits j.t).refl _),
      hy.kill, Limits.comp_zero, Limits.comp_zero]

variable (tw)

lemma glue (hf : T.alpha h B.hq B.hr ≫ f = 0) :
    ∃ R : T.Form K, ∀ i (hi : Room B M i), tw.Local f hi (R.atE _ i.ht) := by
  choose y hy using fun i (hi : Room B M i) => tw.local_exists f hf hi
  have comp {i j} (hi : Room B M i) (hj : Room B M j) (u : i ≤ j) :
      walk u ≫ y j hj = y i hi :=
    ((hy _ hj).compat u hi).uniq (hy _ hi)
  choose z uz _ hz using fun i => exists_room B M i i
  let x (i) := walk (uz i) ≫ y (z i) (hz i)
  have comp' {i j : Post T} (u : i ≤ j) : walk u ≫ x j = x i := by
    obtain ⟨k,a,b,r⟩ := exists_room B M (z i) (z j)
    unfold x
    rw [← comp (hz i) r a, ← comp (hz j) r b,
      walk_trans_assoc, walk_trans_assoc, walk_trans_assoc]
  refine ⟨⟨fun t a ha => x ⟨t,a,ha⟩, ?_, ?_⟩, fun i hi =>
    (hy _ (hz i)).compat (uz i) hi⟩
  · intro t a b ha ab
    have := comp' (show (⟨t,a,ha⟩ : Post T) ≤ ⟨t,b,ha.mono ab⟩ from ⟨le_rfl,ab⟩)
    simpa [walk] using this
  · intro s t a st hs ht
    have := comp' (show (⟨s,a,hs⟩ : Post T) ≤ ⟨t,a,ht⟩ from ⟨st,le_rfl⟩)
    simpa [walk] using this

lemma local_iff {R : T.Form K} :
    (∀ i (hi : Room B M i), tw.Local f hi (R.atE _ i.ht)) ↔
      R.Blind q μ ∧ R.atE _ B.hr = f := by
  constructor
  · intro hl
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha
      obtain ⟨i,ai,_,hi⟩ := exists_room B M ⟨q,a,ha⟩ (start B)
      rw [← walk_form ai, walk, Category.assoc, (hl i hi).lo, Limits.comp_zero]
    · intro t a ha
      obtain ⟨b,hb,ab⟩ := (T.X t).exists_high_ge a
      obtain ⟨i,bi,_,hi⟩ := exists_room B M ⟨t,b,hb⟩ (start B)
      have ai : (⟨t,a,ha⟩ : Post M) ≤ ⟨i.t, i.a, hi.mt⟩ :=
        ⟨bi.1, ab.trans bi.2⟩
      rw [← walk_form ai, ← R.onE_atE μ _ hi.mt i.ht ((tw.fits i.t).refl _),
        (hl i hi).kill, Limits.comp_zero]
    · obtain ⟨i,bi,_,hi⟩ := exists_room B M (start B) (start B)
      rw [← walk_form bi, (hl i hi).eq]
  · rintro ⟨hb,he⟩ i hi
    refine ⟨hb.kill .., ?_, ?_⟩
    · rw [R.alpha_atE, hb.1]
    · rw [walk_form, he]

include tw in
lemma ext {R S : T.Form K}
    (hr : R.Blind q μ) (hs : S.Blind q μ)
    (e : R.atE _ B.hr = S.atE _ B.hr) :
    R = S := by
  ext t a ha
  obtain ⟨i,ai,_,hi⟩ := exists_room B M ⟨t,a,ha⟩ (start B)
  rw [← walk_form ai R, ← walk_form ai S,
    ((tw.local_iff (B := B)).mpr ⟨hr,e⟩ i hi).uniq
      ((tw.local_iff (B := B)).mpr ⟨hs,rfl⟩ i hi)]

include tw in
theorem exists_marked (B : T.Berth h) :
    ∃ P : B.Mark, Marked q μ P.read := by
  obtain ⟨R,hR⟩ := tw.glue (B := B) B.splits.ses.zero
  obtain ⟨hb,he⟩ := tw.local_iff.mp hR
  refine ⟨⟨R,hb.1,he⟩, hb, ?_⟩
  intro L S hs
  obtain ⟨g,hg⟩ := B.splits.ses.cokernel (S.atE _ B.hr) (by rw [S.alpha_atE, hs.1])
  exact ⟨g, tw.ext (B := B) (hb.post g) hs (by rw [Form.post_atE, he, hg])⟩

end
end Twisting
end BSD.P4.Tide

noncomputable section
namespace BSD.P4.PilotImpl

open _root_.CategoryTheory CategoryTheory Ribbon Tide

variable {C : Context} {X Y : Ribbon} {q r : ℝ}

abbrev twist (a : Forge) (v : X.Valid C) (n : ℕ) (h : q ≤ r) :=
  (a.mu v n h).push (Shore.rat C.R)

lemma twisting (a : Forge) (v : X.Valid C)
    (reg : (a.Q v).Regular) {n : ℕ} (hn : a.height ≤ n) (h : q ≤ r) : Twisting h (twist a v n h) where
  regular := reg
  fits := a.fits_push_mu v n h
  factors mr hq hr := by
    rw [a.alpha_eq, a.mu_eq]
    exact (a.sound v).factors hn h mr hq hr
  square k _ mr mt hr ht := by
    rw [a.mu_eq, a.mu_eq, a.alpha_eq, (a.minus q r n).alpha_eq]
    exact ((a.sound v).mv n h k mr mt hr ht).isPushout

variable (hx : X.Valid C) (A : Primary)

abbrev berth (h : q ≤ r) : (hx.calm A).rational.Berth h :=
  ((hx.calm A).berth' (Log.Raw.pack _) h).push (Shore.rat C.R)

lemma exists_marked (h : q ≤ r) :
    ∃ P : (berth hx A h).Mark, Marked q (twist (.plain A) hx A.height h) P.read :=
  (twisting (.plain A) hx (hx.calm A).regular (show _ ≤ A.height from le_rfl) h).exists_marked (berth hx A h)

def mark (h : q ≤ r) := (exists_marked hx A h).choose

lemma marked (h : q ≤ r) :
    Marked q (twist (.plain A) hx A.height h) (mark hx A h).read :=
  (exists_marked hx A h).choose_spec

public def pilot : (hx.calm A).QPilot where
  regular := (hx.calm A).regular
  read h := (mark hx A h).read
  lo h := (mark hx A h).lo
  eq h := (mark hx A h).eq
  nested h k l u := by
    apply (marked hx A h).represents
    apply (marked hx A k).blind.of_factor l
      (s := ((Forge.plain A).contract hx A.height l u).push (Shore.rat C.R))
    unfold twist
    rw [← Tide.Hom.push_comp, (Forge.plain A).contract_mu hx A.height h k]

public lemma mu_pilot (h : q ≤ r)
    (t : ℝ) {a b} (ha : (((X.prim A t).minus q r A.height).wide C).High a)
    (hb : ((X.prim A t).wide C).High b)
    (hf : ((X.prim A t).mu C q r A.height).Allows a b) :
    (Shore.rat C.R).map (((X.prim A t).mu C q r A.height).onE ha hb hf) ≫
      ((pilot hx A).read h).atE t hb = 0 := by
  change (Shore.rat C.R).map ((((Forge.plain A).mu hx A.height h).app t).onE ha hb hf) ≫ _ = 0
  rw [← Tide.Hom.push_onE]
  exact (marked hx A h).blind.kill ..

public theorem eq_read (hx : X.Valid C) (A : Primary)
    {q r} (h : q ≤ r)
    (R : (hx.calm A).rational.Form ((Shore.rat C.R).obj ((hx.calm A).step q r)))
    (lo : ∀ {a} (ha : ((hx.calm A).X q).High a), R.atE q ha = 0)
    (kill : ∀ t {a b} (ha : (((X.prim A t).minus q r A.height).wide C).High a)
      (hb : ((hx.calm A).X t).High b) hf,
      (Shore.rat C.R).map (((X.prim A t).mu C q r A.height).onE ha hb hf) ≫ R.atE t hb = 0)
    (eq : R.atE r ((hx.calm A).berth' (Log.Raw.pack _) h).hr =
      (Shore.rat C.R).map ((hx.calm A).berth' (Log.Raw.pack _) h).π) :
    R = (pilot hx A).read h := by
  refine (twisting (.plain A) hx (hx.calm A).regular (show _ ≤ A.height from le_rfl) h).ext (B := berth hx A h)
    ⟨lo,?_⟩ (marked hx A h).blind (eq.trans ((pilot hx A).eq h).symm)
  intro t a ha
  let j := (Forge.plain A).mu hx A.height h
  obtain ⟨b,hb,ab,_⟩ := (j.app t).both_high (j.app t) a
  have u := kill t ha hb ab
  change (Shore.rat C.R).map ((j.app t).onE ha hb ab) ≫ _ = _ at u
  rw [← Tide.Hom.push_onE] at u
  exact (R.onE_atE _ t ha hb _).symm.trans u

lemma marked_any (h : q ≤ r) {n : ℕ} (hn : A.height ≤ n) :
    Marked q (twist (.plain A) hx n h) (mark hx A h).read := by
  have g : (mark hx A h).read.Blind q (twist (.plain A) hx n h) := by
    rw [← Form.pre_id (mark hx A h).read]
    apply (marked hx A h).blind.pre le_rfl
    intro t
    obtain ⟨g,e⟩ := Ribbon.mu_factor ((Forge.plain A).valid hx t) h hn
    refine ⟨g.push (Shore.rat C.R) _ _,?_⟩
    rw [twist, twist, Tide.Hom.push_app, Tide.Hom.push_app, Tide.id_app]
    erw [Category.comp_id, ← Wide.Hom.push_comp]
    exact congrArg _ e
  let tw := twisting (.plain A) hx (hx.calm A).regular hn h
  obtain ⟨P,hP⟩ := tw.exists_marked (berth hx A h)
  rw [tw.ext (B := berth hx A h) g hP.blind ((mark hx A h).eq.trans P.eq.symm)]
  exact hP

variable {hx A}

lemma legal {hy : Y.Valid C} {B : Primary}
    (f : hx.calm A ⟶ hy.calm B)
    (sq : ∀ {q r : ℝ}, q ≤ r → ∀ t n, ∃ g,
      (X.prim A t).mu C q r n ≫ f.app t =
        g ≫ (Y.prim B t).mu C q r n) :
    Calm.Legal (pilot hx A) (pilot hy B) f := by
  constructor
  intro q r h
  apply (marked_any hx A h (le_max_left _ B.height)).represents
  apply (marked_any hy B h (le_max_right A.height _)).blind.pre le_rfl
  intro t
  obtain ⟨g,hg⟩ := sq h t (max A.height B.height)
  refine ⟨g.push (Shore.rat C.R) _ _,?_⟩
  rw [twist,twist,Tide.Hom.push_app,Tide.Hom.push_app,Tide.Hom.push_app]
  change _ ≫ (f.app t).push _ _ _ = _
  rw [← Wide.Hom.push_comp, ← Wide.Hom.push_comp]
  exact congrArg _ hg

public lemma legal_steer (hx : X.Valid C) (hy : Y.Valid C) (h : X.Steer Y) (A : Primary) :
    Calm.Legal (pilot hx A) (pilot hy A) (hx.steer hy h A) := by
  apply legal
  intro q r le t n
  exact ⟨_, mu_res le (h.link hx hy A t)
    (((h.restrict _).minus q r n).link (hx.tag _) (hy.tag _))⟩

open scoped Kronecker

private lemma minus_has (hx : X.Valid C) {A B : Primary} (f : A ⟶ B) (q r t : ℝ) (n : ℕ) :
    Has C ((X.prim A t).minus q r n) ((X.prim B t).minus q r n)
      (f.hom.matrix ⊗ₖ (1 : Matrix (Leg.wafer n) _ ℤ)) :=
  unary_has hx ((Wrd.Unary.primary f.hom t).tensor (.one (Leg.plate () q r n)))
    (f.hom.isEquivariant.tensor (Coeff.Hom.isEquivariant (𝟙 (Leg.plate () q r n).coeff)))

public lemma legal_coeff (hx : X.Valid C) {A B : Primary} (f : A ⟶ B) :
    Calm.Legal (pilot hx A) (pilot hx B) (hx.coeff f) := by
  apply legal
  intro q r le t n
  exact ⟨_, mu_arrow le _ (primary_has hx f.hom t) (minus_has hx f q r t n)⟩

public lemma legal_prune {b : Branch} (h : b.Run C X Y) (A : Primary) :
    Calm.Legal (pilot h.src A) (pilot h.tgt A) (h.prune A) := by
  apply legal
  intro q r le t n
  exact ⟨_, (h.unary (Wrd.Unary.mu (X.prim A t).coeff le n)
    (WW.muMat_equivariant _ _ _ _ n)).symm⟩

end BSD.P4.PilotImpl

end
end OAI.NumberTheory.BirchSwinnertonDyer
