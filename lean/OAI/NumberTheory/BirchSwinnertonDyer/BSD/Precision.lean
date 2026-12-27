module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic

/-!
# Compression at finite PM precision

For composition, see [Stable](P6/Precision/Stable.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

open BSD.Log BSD.SharedCat

namespace BSD.P3.Vol.PMBase

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {W : C}

abbrev fromExact (A : PMBase W I) : A.arch.exact.Cat ⥤ A.Cat :=
  A.arch.fromExact.functor ⋙ A.static.functor

lemma fromExact_reindex {J : Type*} {A : PMBase W I} {B : PMBase W J} {r : J → I}
    (ha : Reindex A.arch.exact.ctrl r B.arch.exact.ctrl)
    (hb : Reindex A.ctrl r B.ctrl) {X Y : A.arch.exact.Cat} (f : X ⟶ Y) :
    B.fromExact.map (ha.functor.map f) = hb.functor.map (A.fromExact.map f) := rfl

def fromExactRep (A : PMBase W I) {X Y : A.arch.exact.Cat} (f : X ⟶ Y) :
    Proj.Rep (A.fromExact.obj X) (A.fromExact.obj Y) :=
  A.static.mapRep (A.arch.fromExact.mapRep f.rep)

@[simp] lemma fromExactRep_mat (A : PMBase W I) {X Y : A.arch.exact.Cat} (f : X ⟶ Y) :
    (A.fromExactRep f).mat = staticMF f.mat := rfl

lemma fromExact_map (A : PMBase W I) {X Y : A.arch.exact.Cat} (f : X ⟶ Y) :
    A.fromExact.map f = (A.fromExactRep f).arrow := rfl

end BSD.P3.Vol.PMBase

namespace BSD.P6

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I : Type*} {W : C} {b : PBase W I}

/-- Soft precision, and positive or bilateral choice for PM interval. -/
structure Precision (b : PBase W I) where
  prec : I → ℝ
  prec_nonneg : ∀ i, 0 ≤ prec i
  moderate : Moderate b.u prec
  bi : Bool

namespace Precision


/-- PM precision base. -/
abbrev base (p : Precision b) : PMBase W I where
  u := b.u
  S := b.S
  prec := p.prec
  prec_nonneg := p.prec_nonneg
  pos := b.roof
  pos_nonneg i := (b.roof_pos i).le
  neg i := if p.bi then b.roof i else 0
  neg_nonneg i := by split; exact (b.roof_pos i).le; exact le_rfl

variable [CostLinear ℝ C]

abbrev Cat (p : Precision b) := p.base.Cat

abbrev embed (p : Precision b) : b.arch.Cat ⥤ p.Cat := p.base.fromExact

@[instance_reducible] def obj (p : Precision b) (X : PCat b) (d : PLevel b.u) : p.Cat :=
  p.embed.obj (X.cut d)

def π (p : Precision b) (X : PCat b) (d e : PLevel b.u) :
    p.obj X d ⟶ p.obj X e :=
  p.embed.map (X.cutπ d e)

variable (p : Precision b) {X Y Z : PCat b}

/-- Arrow allowed (delay nonnegative for positive PM). -/
def Ok (f : X ⟶ Y) : Prop := p.bi = false → Del 0 f

lemma ok_of_bi (h : p.bi = true) (f : X ⟶ Y) : p.Ok f :=
  fun h' => by simp [h] at h'

lemma ok_of_del {f : X ⟶ Y} (hf : Del 0 f) : p.Ok f := fun _ => hf

@[simp] lemma ok_id : p.Ok (𝟙 X) := p.ok_of_del (Del.id _)

@[simp] lemma ok_zero : p.Ok (0 : X ⟶ Y) := p.ok_of_del Del.zero


variable {p}

lemma Ok.exists_del {f : X ⟶ Y} (hf : p.Ok f) :
    ∃ a, (p.bi = false → 0 ≤ a) ∧ Del a f := by
  by_cases h : p.bi = false
  · exact ⟨_, fun _ => le_rfl, hf h⟩
  obtain ⟨a,ha⟩ := f.bounded
  exact ⟨a, fun h' => (h h').elim, ha⟩

lemma Ok.add {f g : X ⟶ Y} (hf : p.Ok f) (hg : p.Ok g) : p.Ok (f+g) :=
  fun h => (hf h).add (hg h)

lemma Ok.neg {f : X ⟶ Y} (hf : p.Ok f) : p.Ok (-f) := fun h => (hf h).neg

lemma Ok.sub {f g : X ⟶ Y} (hf : p.Ok f) (hg : p.Ok g) : p.Ok (f-g) :=
  fun h => (hf h).sub (hg h)

lemma Ok.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : p.Ok f) (hg : p.Ok g) : p.Ok (f ≫ g) :=
  fun h => by simpa using (hf h).comp (hg h)


omit [CostLinear ℝ C] in
lemma envelope_cut_of_decay {x y : I → RList}
    {F : PMatrix (End (Formal.of W)) y x} {a : ℝ} {h : PCoord y x → ℝ}
    (ha : p.bi = false → 0 ≤ a) (hF : F.Decay b a h)
    (d e : PLevel b.u) (w : I → ℝ)
    (hw : ∀ z, w z.1 * b.rate z.1 ≤ h (PCoord.ofCut d e z)) :
    ∃ c, 0 < c ∧ PMBase.Envelope b.u p.base.neg b.roof (fun i => -c * w i) (F.cut d e) := by
  obtain ⟨K,hK,_,hF⟩ := hF
  refine ⟨K⁻¹, by positivity, max K (-a), by positivity,
    ((((hF.pm.reindex (PCoord.ofCut d e)).mono (PCoord.poly_ofCut d e)).relax ?_ ?_).of_le ?_)⟩
  · intro z
    change -(max K (-a)) * (if p.bi then b.roof z.1 else 0) ≤ a
    split
    · rw [neg_mul, neg_le]
      exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (b.one_le_roof _))
    · rename_i hb; simpa using ha (Bool.eq_false_iff.mpr hb)
  · exact fun _ => mul_le_mul_of_nonneg_right (le_max_left ..) (b.roof_pos _).le
  · intro z
    have := b.rate_pos z.1
    change -_ / (K * b.rate z.1) ≤ _
    field_simp; linarith [hw z]


lemma Ok.good {f : X ⟶ Y} (hf : p.Ok f) (d e : PLevel b.u) :
    p.base.ctrl.Good (f.mat.cut d e) := by
  refine ⟨Y.format.cut_size e, X.format.cut_size d, fun i r c =>
    f.supported i r.val c.val, ?_⟩
  obtain ⟨a,ha,h⟩ := hf.exists_del
  have h' : f.mat.Delay b a := h
  obtain ⟨c,_,hw⟩ := envelope_cut_of_decay ha h'.decay d e (fun _ => 0)
    (fun _ => by rw [zero_mul]; apply PMatrix.drop_nonneg)
  simpa only [mul_zero] using hw

omit [CostLinear ℝ C] in
private lemma depth_const (X : PCat b) (i r c) (h : (X.l i).d r ≠ (X.l i).d c) :
    X.e.const i r c = 0 := by
  rw [PMatrix.const_apply, X.depth i r c h, map_zero]

lemma cut_mat_left (f : X ⟶ Y) {e k : PLevel b.u} (h : k ≤ e) (d : PLevel b.u) :
    Y.e.const.cut e k * f.mat.cut d e = f.mat.cut d k := by
  rw [(Y.e.const.respects_of_depth (depth_const Y) h).cut_mul, f.e_mat]

lemma cut_mat_right (f : X ⟶ Y) {d e : PLevel b.u} (h : d ≤ e) (k : PLevel b.u) :
    f.mat.cut e k * X.e.const.cut d e = f.mat.cut d k := by
  rw [f.mat.cut_mul_right_of_depth X.e.const (depth_const X) h, f.mat_e]


variable (p)

lemma obj_e (X : PCat b) (d : PLevel b.u) : (p.obj X d).e = X.e.const.cut d d := rfl

def cutRep (d e : PLevel b.u) (f : X ⟶ Y) (hf : p.Ok f) :
    Proj.Rep (p.obj X d) (p.obj Y e) where
  mat := f.mat.cut d e
  good := hf.good d e
  right := .of_eq (p.obj Y e).size (p.obj X d).size (cut_mat_right f le_rfl e)
  left := .of_eq (p.obj Y e).size (p.obj X d).size (cut_mat_left f le_rfl d)

/-- Compression to a finite pair of prefixes, as a PM precision arrow. -/
def cut (d e : PLevel b.u) (f : X ⟶ Y) (hf : p.Ok f) :
    p.obj X d ⟶ p.obj Y e :=
  (p.cutRep d e f hf).arrow

@[simp] lemma cut_id (X : PCat b) (d e : PLevel b.u) :
    p.cut d e (𝟙 X) p.ok_id = p.π X d e := rfl

@[simp] lemma π_self (X : PCat b) (d : PLevel b.u) : p.π X d d = 𝟙 _ := rfl

@[simp] lemma cut_zero (d e : PLevel b.u) : p.cut d e (0 : X ⟶ Y) p.ok_zero = 0 := rfl


variable {d e k : PLevel b.u}

lemma cut_add {f g : X ⟶ Y} (hf : p.Ok f) (hg : p.Ok g) :
    p.cut d e (f+g) (hf.add hg) = p.cut d e f hf + p.cut d e g hg := rfl

lemma cut_neg {f : X ⟶ Y} (hf : p.Ok f) :
    p.cut d e (-f) hf.neg = -p.cut d e f hf := rfl

lemma cut_sub {f g : X ⟶ Y} (hf : p.Ok f) (hg : p.Ok g) :
    p.cut d e (f-g) (hf.sub hg) = p.cut d e f hf - p.cut d e g hg := rfl

lemma cut_eq_iff {f g : X ⟶ Y} (hf : p.Ok f) (hg : p.Ok g) :
    p.cut d e f hf = p.cut d e g hg ↔
      p.base.ctrl.Rel (f.mat.cut d e) (g.mat.cut d e) :=
  (p.cutRep d e f hf).arrow_eq_iff (p.cutRep d e g hg)

lemma comp_cut_eq_iff {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hf : p.Ok f) (hg : p.Ok g) (hh : p.Ok h) :
    p.cut d e f hf ≫ p.cut e k g hg = p.cut d k h hh ↔
      p.base.ctrl.Rel (g.mat.cut e k * f.mat.cut d e) (h.mat.cut d k) :=
  ((p.cutRep d e f hf).comp (p.cutRep e k g hg)).arrow_eq_iff (p.cutRep d k h hh)


lemma cut_static {f : X ⟶ Y} (hf : p.Ok f) (hs : f.Static) :
    p.cut d e f hf = p.embed.map (f.cut d e) :=
  congrArg Proj.Rep.arrow (show p.cutRep d e f hf = p.base.fromExactRep (f.cut d e)
    from Proj.Rep.ext (show f.mat.cut d e = f.floor.const.cut d e by rw [hs]))

lemma cut_comp_of_respects {f : X ⟶ Y} {g : Y ⟶ Z} (hf : p.Ok f) (hg : p.Ok g)
    (h : g.mat.Respects e k) :
    p.cut d k (f ≫ g) (hf.comp hg) = p.cut d e f hf ≫ p.cut e k g hg := by
  symm
  rw [comp_cut_eq_iff]
  exact .of_eq (p.obj Z k).size (p.obj X d).size (h.cut_mul ..)


@[reassoc] lemma cut_π {f : X ⟶ Y} (hf : p.Ok f) (h : k ≤ e) :
    p.cut d e f hf ≫ p.π Y e k = p.cut d k f hf := by
  rw [← cut_id, comp_cut_eq_iff]
  exact .of_eq (p.obj Y k).size (p.obj X d).size (cut_mat_left f h d)

@[reassoc] lemma π_cut {f : X ⟶ Y} (hf : p.Ok f) (h : d ≤ e) :
    p.π X d e ≫ p.cut e k f hf = p.cut d k f hf := by
  rw [← cut_id, comp_cut_eq_iff]
  exact .of_eq (p.obj Y k).size (p.obj X d).size (cut_mat_right f h k)

@[reassoc] lemma π_π (X : PCat b) (h : k ≤ e) :
    p.π X d e ≫ p.π X e k = p.π X d k :=
  p.cut_π p.ok_id h

@[reassoc] lemma π_π' (X : PCat b) (h : d ≤ e) :
    p.π X d e ≫ p.π X e k = p.π X d k :=
  p.π_cut p.ok_id h

@[reassoc] lemma π_split (X : PCat b) (h : d ≤ e) :
    p.π X d e ≫ p.π X e d = 𝟙 _ := by rw [p.π_π _ h, π_self]

lemma π_epi (X : PCat b) (h : e ≤ d) : IsSplitEpi (p.π X d e) :=
  ⟨⟨⟨_, p.π_split X h⟩⟩⟩

lemma π_mono (X : PCat b) (h : d ≤ e) : IsSplitMono (p.π X d e) :=
  ⟨⟨⟨_, p.π_split X h⟩⟩⟩


section Reindex

variable {J : Type*} {c : PBase W J} {r : J → I}

/-- Joint reindexing (on PCat and PM categories). -/
structure Change (p : Precision b) (q : Precision c) (r : J → I) : Prop where
  can : b.CanReindex c r
  bi : p.bi = true → q.bi = true
  re : Reindex p.base.ctrl r q.base.ctrl

lemma change_id : p.Change p id :=
  ⟨b.can_id, id, .id _⟩

variable {p} {q : Precision c}

lemma Change.trans {K : Type*} {b' : PBase W K} {s : K → J} {q' : Precision b'}
    (hr : p.Change q r) (hs : q.Change q' s) :
    p.Change q' (fun k => r (s k)) :=
  ⟨hr.can.trans hs.can, fun h => hs.bi (hr.bi h), hr.re.trans hs.re⟩

lemma Change.soft (hr : b.CanReindex c r) (hb : p.bi = true → q.bi = true)
    {K : ℝ} (hK : 0 < K) {v : J → ℝ} (hv : Poly c.u v)
    (hp : ∀ j, K * q.prec j ≤ p.prec (r j) + v j) :
    p.Change q r := by
  obtain ⟨L,hL,_,h⟩ := hr.bounds
  refine ⟨hr,hb,(p.base.rePull r).trans ((p.base.pull r).weaken_soft q.base
    hr.param hr.supp (zero_lt_one.trans_le hL) ?_ h hK hv hp)⟩
  intro j
  by_cases bi : p.bi = true
  · simpa [base,bi,hb bi] using h j
  · change (if p.bi then _ else (0 : ℝ)) ≤ _
    rw [_root_.ite_eq_right bi]
    exact mul_nonneg (by positivity) (q.base.neg_nonneg j)


lemma Change.of_le (hr : b.CanReindex c r) (hb : p.bi = true → q.bi = true)
    (hp : ∀ j, q.prec j ≤ p.prec (r j)) : p.Change q r :=
  .soft hr hb zero_lt_one (Poly.const _ 0) (by simpa)

abbrev Change.functor (hr : p.Change q r) : p.Cat ⥤ q.Cat :=
  hr.re.functor

lemma Ok.reindex {f : X ⟶ Y} (hf : p.Ok f) (hr : p.Change q r) :
    q.Ok ((PCat.reindex hr.can).map f) := by
  intro h
  refine (hf ?_).map _
  exact Bool.eq_false_iff.mpr (fun h' => by simpa [h] using hr.bi h')

lemma Change.re_obj (hr : p.Change q r) (X : PCat b) (d : PLevel b.u) :
    hr.functor.obj (p.obj X d) =
      q.obj ((PCat.reindex hr.can).obj X) (d.reindex hr.can) := rfl

lemma Change.re_cut (hr : p.Change q r) {f : X ⟶ Y} (hf : p.Ok f) :
    hr.functor.map (p.cut d e f hf) =
      q.cut (d.reindex hr.can) (e.reindex hr.can)
        ((PCat.reindex hr.can).map f) (hf.reindex hr) := rfl

lemma Change.re_π (hr : p.Change q r) (X : PCat b) (d e : PLevel b.u) :
    hr.functor.map (p.π X d e) =
      q.π ((PCat.reindex hr.can).obj X) (d.reindex hr.can) (e.reindex hr.can) := rfl

end Reindex

end Precision
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
