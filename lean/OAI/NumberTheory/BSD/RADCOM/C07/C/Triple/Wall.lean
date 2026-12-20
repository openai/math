module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Base
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Charge
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ActBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.UnaryAPI
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet Filter

set_option linter.unusedSectionVars false

lemma Above.dp {c} (h : Above 0 c) (s) : (diag s c).DP s where
  toWidth := width_diag ..
  diag := d_diag ..
  pd := (d_diag ..).posDefOn_iff.mpr fun i hi => by simp [hi, h i]

namespace HTriple

/-- For large widths we can subtract D. -/
lemma eventually_pd {D : HMat ℕ} {s} (hd : D.Width s) :
    ∀ᶠ b in atTop, ∀ {c}, Above b c → (diag s c - D).PD s := by
  obtain ⟨q, hq, le⟩ := (HMat.PD.diagId s).exists_le_rat_smul hd.on
  filter_upwards [eventually_ge_atTop q] with b hb c hc
  have m : (diag s c - q • HMat.diagId s).PD s := by
    refine ⟨(width_diag ..).sub ((HMat.Width.diagId _).rat_smul _),
      ((d_diag ..).sub ((HMat.Diagonal.diagId _).rat_smul _)).posDefOn_iff.mpr ?_⟩
    intro i hi
    simpa [HMat.diagonal_sub, hi, HMat.diagonal_rat_smul, HMat.diagonal_diagId,
      sub_pos] using hb.trans_lt (hc i)
  exact m.of_le ((width_diag ..).sub hd) (sub_le_sub_left le _)

variable [EvalTheory] {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] {p : Nat.Primes}

/-- Fixed prime, evaluation, engine. -/
structure Stage (T : Tower) (W : Coh) [W.Coords] (p : Nat.Primes) where
  d : ℝ
  ω : (W.place p).Ev
  Y : Tests T W.C
  hp : T.E.Good p
  e : Motor d ω Y

variable [Coh.MarkerAPI] [Coh.HWallsAPI] [Tower.BaseMultAPI] [LitMult.Arithmetic]
    [Pen.Laws] [EvalFlatTheory] [Coh.HJetAPI]
    {s t : Finset ℕ} (P : Stage T W p)
local notation "v" => W.place p

namespace Stage

lemma nn : 0 ≤ P.d := P.e.pos.le

/-- Reduced marker. -/
def F (s : Finset ℕ) := (W.marker T s).red v P.d

lemma sound (s) : (P.F s).Sound ((v).Flat P.d) where
  toEx := (W.marker_pd T s).toEx.red _ _ (fun _ h => (W.neutral_horiz _ h).bundle)
  toLinear := (W.marker_pd T s).toLinear.red _ _
  nonempty := Pen.pd_nonempty s
  all _ h := (v).flat_red P.nn (W.neutral_horiz _ h).bundle

lemma act {A B : HMat ℕ} (ha : A.PD s) (hb : B.PD s) {x} (hx : x ∈ T.H (B-A)) :
    (P.F s).map A B x =
      W.actAt T.E p P.d A B (T.baseMult (B-A) x) := by
  have h := (v).specializes_arr P.nn (W.neutral_horiz T.E ha).bundle
    (W.neutral_horiz T.E hb).bundle (W.mark_on T A B x)
  rw [Coh.actAt, ← W.eta_mark T ha hb hx]
  exact h.shadow.symm

lemma rep_mul {X Y : Cable T W.C} {b} (hd : Disjoint s t)
    (hx : X.Rep s b (P.F s)) (hy : Y.Rep t b (P.F t)) :
    (X*Y).Rep (s ∪ t) b (P.F (s ∪ t)) :=
  Cable.joint_rep hx hy (P.sound _).fine
    (((W.marker_product T hd).red v P.d).toJoint.restrict
      rfl rfl hx.grid_subset hy.grid_subset
      ⟨by intros; rfl, by intros; rfl⟩ ⟨by intros; rfl, by intros; rfl⟩) hd

end Stage

/-- Wall data on stage P. -/
structure Bar (P : Stage T W p) (s : Finset ℕ) where
  r : QRow ℕ
  k : ℚ
  site : T.E.dyadic
  ray : r.HorizontalRay .E s
  pos : 0 < k

namespace Bar

variable {P} (R : Bar P s) {A : HMat ℕ}

def D : HMat ℕ := R.k • R.r.sq
def m : LitMult T.E := LitMult.wall T.E .E R.r R.site.val R.k
def u (A : HMat ℕ) := W.actAt T.E p P.d (A - R.D) A R.m

lemma width : R.D.Width s := R.ray.width.rat_smul _

def dom := {A | (A - R.D).PD s}

lemma back (ha : A ∈ R.dom) : (A - R.D).PD s := ha

lemma step (ha : A ∈ R.dom) : A.PD s := by
  simpa [D] using R.ray.add_pd (R.back ha) R.pos.le

abbrev H := (P.F s).shift (-R.D)
abbrev F' := (P.F s).over R.dom

lemma sub : R.dom ⊆ (P.F s).dom := fun _ ha => R.step ha

lemma hEx : R.H.Ex := (P.sound _).ex.shift _

lemma hdom : R.H.dom = R.dom := by
  ext A
  rw [(P.sound s).mem_shift R.width.neg, ← sub_eq_add_neg]
  rfl

lemma fEx : R.F'.Ex :=
  (P.sound _).ex.over R.sub (R.hdom ▸ R.hEx.toDomain)

lemma on (A) : R.u A :ₒ (P.F s).obj (A - R.D) ⟶ (P.F s).obj A := W.actAt_on ..

lemma mono (ha : A ∈ R.dom) : (R.u A).Mono := by
  simpa [u, m, D] using
    W.actAt_wall_mono T.E P.hp P.nn (R.back ha) R.ray R.site.property R.pos.le

lemma adm : LitMult.Adm R.D R.m :=
  R.ray.adm (T.E.dyadic_le_tors R.site.property) R.pos.le

lemma hom : R.H.HomOn R.F' R.u R.dom where
  on {A} _ := by
    simpa only [sub_eq_add_neg] using! R.on A
  natural {A B x} ha hb hx := by
    change (P.F s).map _ _ _ ⊚ _ = _ ⊚ (P.F s).map (A + -R.D) (B + -R.D) x
    have e : B - R.D - (A - R.D) = B - A := by abel
    rw [P.act (R.step ha) (R.step hb) hx, ← sub_eq_add_neg, ← sub_eq_add_neg,
      P.act (R.back ha) (R.back hb) (e.symm ▸ hx), e]
    exact W.actAt_central p P.nn (R.back ha) (R.step ha) (R.back hb) (R.step hb)
      e.symm (by simpa using R.adm)
      (e.symm ▸ T.adm_baseMult ((R.step hb).allowed.sub (R.step ha).allowed) hx)

lemma cut : R.F'.FlatCut (fun A => (R.u A).im) :=
  R.hom.flatCut_im_of_mono (fun _ => R.mono) R.hEx R.fEx.toLex R.hdom.symm.subset

def G := R.F'.quot (fun A => (R.u A).im)

lemma add_mem {A : HMat ℕ} (ha : A.PD s) : A + R.D ∈ R.dom := by
  change (A + R.D - R.D).PD s
  rwa [add_sub_cancel_right]

lemma sound : R.G.Sound ((v).Flat P.d) where
  toEx := R.cut.quot R.fEx
  toLinear := ((P.sound s).linear.over R.sub).quot R.cut.toStable
  nonempty := ⟨_, R.add_mem (HMat.PD.diagId s)⟩
  all A ha := by
    have e :
        (v).spec P.d (W.horiz T.E A) (W.act T.E (A - R.D) A R.m).im =
        (R.u A).im := by
      simpa [u, m, D] using W.spec_act_wall_im T.E P.hp P.nn
        (R.back ha) R.ray R.site.property R.pos.le
    change (v).Flat _ (((v).red P.d (W.horiz T.E A)).quot (R.u A).im)
    rw [← e]
    exact (v).flat_spec_quot P.nn ((W.extended _).dom
      ⟨(W.neutral_horiz _ (R.step ha)).bundle,
       by simpa using (W.act T.E (A - R.D) A R.m).im_le_full⟩)

local notation "L" => P.ω.len.obj

lemma len (ha : A ∈ R.dom) :
    L (R.G.obj A) = L ((P.F s).obj A) - L ((P.F s).obj (A - R.D)) := by
  have lo {B : HMat ℕ} (h : B.PD s) : P.ω.len.Local ((P.F s).obj B).full :=
    P.ω.local_full ((P.sound s).all h).killed.isLocal
  rw [← (R.on A).src, ← P.ω.len.arr_of_mono (R.mono ha) (by
    rw [(R.on A).src]
    exact lo (R.back ha))]
  exact P.ω.len.obj_quot (lo (R.step ha)) (R.cut.le ha)

lemma quad (ha : A ∈ R.dom) :
    (R.G.gram P.Y L A).quad R.r.adj = 0 := by
  have ff := (P.sound s).imp (fun _ => Coh.Place.Flat.killed)
  have f := P.e.rate ff (R.back ha) R.ray.integral R.ray.cols R.pos.le
  have f' := P.e.rate ff (R.back ha) R.ray.integral R.ray.cols (add_nonneg R.pos.le R.pos.le)
  have g := P.e.rate (R.sound.imp (fun _ => Coh.Place.Flat.killed))
    ha R.ray.integral R.ray.cols R.pos.le
  rw [Rat.cast_add, add_smul, ← add_assoc, ← D, sub_add_cancel] at f'
  rw [← D, sub_add_cancel] at f
  rw [← D, R.len (R.add_mem (R.step ha)), R.len ha, add_sub_cancel_right] at g
  apply (mul_eq_zero.mp _).resolve_left (Rat.cast_pos (K := ℝ) |>.mpr R.pos).ne'
  linear_combination f' - 2 * f - g

/-- Widths large enough to subtract D. -/
def Wide (b : ℚ) := ∀ {c}, Above b c → diag s c ∈ R.dom

lemma eventually_wide : ∀ᶠ b in atTop, R.Wide b := eventually_pd R.width

def port : Port T W.C where
  tgt := Cable.fromPen s R.G
  q c := R.F'.proj (fun A => (R.u A).im) (diag s c)

variable {b : ℚ} {c : Widths}

lemma rep (h : R.Wide b) : R.port.tgt.Rep s b R.G :=
  Cable.rep_fromPen R.sound.fine rfl h

lemma pkt (h : R.Wide b) : R.port.tgt.Sound ((v).Flat P.d) s b where
  rep := ⟨_, R.rep h⟩
  all hc := R.sound.all (h hc)

lemma charge (h : R.Wide b) (hc : Above b c) :
    R.port.tgt.charge P.ω.len P.Y s b c R.r = 0 :=
  (P.e.toEngine.charge_eq (R.pkt h) (R.rep h) hc _).trans (R.quad (h hc))

lemma ker (h : R.Wide b) (hc : Above b c) : (R.port.q c).ker = (R.u (diag s c)).im :=
  R.cut.ker_proj (h hc)

lemma valid {X : Cable T W.C} (h : R.Wide b) (hx : X.Rep s b (P.F s)) :
    R.port.Valid v P.d b s X where
  tgt := R.pkt h
  q := {
    on := fun hc => by
      rw [← hx.obj hc]
      exact R.cut.proj.on (h hc)
    epi := fun _ => R.F'.epi_proj ..
    natural := by
      intro c i q x hc hq hg
      by_cases hi : i ∈ s
      · rw [← hx.map hc hq hg hi, ← (R.rep h).map hc hq hg hi, ← diag_step hi]
        exact R.cut.proj.natural (h hc) (h (hc.step i hq.le)) (by simpa [diag_step hi])
      · rw [(R.rep h).off hc hq hg hi, hx.off hc hq hg hi,
          ← hx.obj hc]
        simp only [port, diag_step' hi]
        have hv := R.cut.proj.on (h hc)
        exact (Arr.id_comp hv.tgt).trans (Arr.comp_id hv.src).symm
  }

end Bar

namespace Stage

/-- The kernel condition common to reads of single packets and
products of reads. -/
structure Reader (g : ℕ → T.E.dyadic) (s : Finset ℕ) (c : Widths) (f : W.C.Arr) : Prop where
  src : f.src = (v).red P.d (W.horiz T.E (diag s c))
  le {z} : z ∈ s → color z = .E →
    W.hjetAt T.E .E p P.d (diag s c) z (g z).val 1 ≤ f.ker

lemma Reader.mul {P : Stage T W p} {g c} {a b : W.C.Arr}
    (ha : P.Reader g s c a) (hb : P.Reader g t c b)
    (hd : Disjoint s t) (hc : Above 0 c) :
    P.Reader g (s ∪ t) c (a*b) := by
  have hs := hc.dp s
  have ht := hc.dp t
  have eq := W.horiz_add T.E hs.toPD ht.toPD hd
  constructor
  · rw [Arr.src_mul, ha.src, hb.src, diag_union hd, eq, Coh.Place.red_mul_red]
  intro z hz col
  rw [Coh.hjetAt, diag_union hd, eq]
  rcases Finset.mem_union.mp hz with hz | hz
  · rw [W.hjet_add_left T.E hs ht hd hz col,
      ((W.reg_hjet T.E hs hz col _ _).dom v).spec_mul_red_full P.nn
        (W.neutral_horiz _ ht.toPD).bundle, ← hb.src]
    exact (mul_le_mul' (ha.le hz col) le_rfl).trans (a.ker_mul_le b)
  · rw [W.hjet_add_right T.E hs ht hd hz col,
      ((W.reg_hjet T.E ht hz col _ _).dom v).spec_red_full_mul P.nn
        (W.neutral_horiz _ hs.toPD).bundle, ← ha.src]
    exact (mul_le_mul' le_rfl (hb.le hz col)).trans (a.mul_ker_le b)

section unary

variable {z : ℕ}

lemma line_rep (z) : (line T W p P.d z).Rep {z} 1 (P.F {z}) :=
  Cable.rep_fromPen (P.sound _).fine rfl
    (fun hc => ((hc.mono zero_le_one).dp _).toPD)

lemma line_src (z) : (line T W p P.d z).Sound ((v).Flat P.d) {z} 1 where
  rep := ⟨_, P.line_rep z⟩
  all hc := (P.sound _).all ((P.line_rep z).mem hc)

variable (hz : color z = .E) (j : T.E.dyadic) {c : Widths}

def axis (hz : color z = .E) (j : T.E.dyadic) : Bar P {z} :=
  ⟨QMat.unitRow z, 1, j, .unitRow (Finset.mem_singleton_self _) hz, one_pos⟩

local notation "R" => P.axis hz j

lemma axis_back (c) :
    diag {z} c - (R).D = (c z - 1) • HMat.diagId {z} := by
  simp [diag_singleton, Bar.D, axis, QMat.sq_unitRow, sub_smul]

lemma axis_wide : (R).Wide 1 := by
  intro c hc
  change (diag _ _ - _).PD _
  rw [axis_back]
  exact (HMat.PD.diagId _).rat_smul (sub_pos.mpr (hc z))

lemma axis_im (hc : Above 1 c) :
    ((R).u (diag {z} c)).im = hPkt T W p P.d z j c := by
  simpa only [Bar.u, axis, Bar.D, QMat.sq_unitRow, Bar.m, Rat.cast_one] using!
    W.actAt_axis_im T.E P.hp P.nn ((hc.mono zero_le_one).dp _)
      (Finset.mem_singleton_self z) hz j.property zero_le_one
      (by simp; exact_mod_cast hc z)

lemma unit_reader {g : ℕ → T.E.dyadic} (hj : g z = j) (hc : Above 1 c) :
    P.Reader g {z} c ((R).port.q c) where
  src := ((R).cut.proj.on (P.axis_wide hz j hc)).src
  le hi _ := by
    rw [Finset.mem_singleton.mp hi]
    rw [hj, (R).ker (P.axis_wide hz j) hc, P.axis_im hz j hc]

lemma size (hc : Above 1 c) :
    P.ω.len.obj ((R).port.tgt.obj c) = P.d := by
  have f {q : ℚ} (hq : 0 < q) :
      P.ω.len.obj ((P.F {z}).obj (q • HMat.diagId {z})) = P.d * q := by
    change P.ω.len ((v).red _ (W.horiz T.E _)).full = _
    rw [W.horiz_axis T.E z hq]
    have b := W.bundle_unary z q
    rw [← (v).spec_full P.nn b, P.ω.len_spec P.nn (b.dom_full _)]
    change P.d * W.r (W.unary _ _) = _
    rw [W.r_unary, max_eq_left (by positivity)]
  rw [← ((R).rep (P.axis_wide hz j)).obj hc, (R).len (P.axis_wide hz j hc),
    axis_back, diag_singleton, f (one_pos.trans (hc z)), f (sub_pos.mpr (hc z)),
    Rat.cast_sub, Rat.cast_one]
  ring

end unary

def rail {z : ℕ} (hz : color z = .E) (i : T.E.dyadic → T.E.dyadic) :
    Rail T W.C T.E.dyadic where
  src := line T W p P.d z
  pkt x := (P.axis hz (i x)).port.tgt
  read x := (P.axis hz (i x)).port.q

lemma rail_horizontal {z : ℕ} (hz : color z = .E) (i : T.E.dyadic → T.E.dyadic) :
    (P.rail hz i).Horizontal P.d P.ω z i where
  valid := {
    src := P.line_src z
    pkt := fun x => (P.axis hz (i x)).pkt (P.axis_wide hz _)
    read := fun x => ((P.axis hz (i x)).valid (P.axis_wide hz _) (P.line_rep z)).q
    size := fun hc x => P.size hz (i x) hc }
  src := rfl
  read hc x := by rw [← P.axis_im hz _ hc]; rfl

end Stage

lemma Bar.kernel {P : Stage T W p} (R : Bar P s) {b c g f} (hb : R.Wide b)
    (hc : Above b c) (hd : (diag s c).DP s)
    (m : MatchedWall T.E .E s s R.r R.site.val R.k (fun z => (g z : T.E.dyadic).val) (fun _ => 1))
    (h : P.Reader g s c f) :
    (R.port.q c).ker ≤ f.ker := by
  rw [R.ker hb hc]
  exact (W.actAt_wall_matched T.E P.hp P.nn hd (R.back (hb hc)) m).trans
    (Finset.sup_le (fun z hz => h.le hz (m.axes z hz)))

lemma Stage.triple
    {x y z : ℕ} (nd : [x,y,z].Nodup) (col : ∀ i ∈ ({x,y,z} : Finset ℕ), color i = .E)
    {a b : ℤ} {i j k : T.E.dyadic → T.E.dyadic}
    (rel : ∀ g, i g - a • j g + b • k g = 0) :
    ∃ A B C : Rail T W.C T.E.dyadic, A.Horizontal P.d P.ω x i ∧ B.Horizontal P.d P.ω y j ∧
      C.Horizontal P.d P.ω z k ∧ Triple P.d P.ω P.Y a b x y z A B C := by
  let S : Finset ℕ := {x,y,z}
  have mx : x ∈ S := by simp [S]
  have my : y ∈ S := by simp [S]
  have mz : z ∈ S := by simp [S]
  simp at nd
  obtain ⟨⟨xy,xz⟩, yz⟩ := nd
  have hx := col x mx
  have hy := col y my
  have hz := col z mz
  have U : S = {x} ∪ {y} ∪ {z} := by simp [S]
  have d₁ : Disjoint ({x} : Finset ℕ) {y} := Finset.disjoint_singleton.mpr xy
  have d₂ : Disjoint ({x} ∪ {y} : Finset ℕ) {z} :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton.mpr xz, Finset.disjoint_singleton.mpr yz⟩
  let g := fun n t => if t = x then i n else if t = y then j n else k n
  have gx n : g n x = i n := ite_eq_left rfl
  have gy n : g n y = j n := by simp [g, Ne.symm xy]
  have gz n : g n z = k n := by simp [g, Ne.symm xz, Ne.symm yz]
  let r := tripleRow a b x y z
  have hit n : T.E.RowHit .E S (fun t => (g n t).val) r 0 := by
    have ht (t) (mt : t ∈ S) := T.E.hit (a := .E) t (fun t => (g n t).val) mt (col t mt)
    have h := ((ht x mx).sub ((ht y my).zsmul a)).add ((ht z mz).zsmul b)
    rw [gx, gy, gz] at h
    change T.E.RowHit .E _ _ _ ((i n - a • j n + b • k n).val) at h
    rw [rel] at h
    exact h
  have ne : r ≠ 0 := by
    intro h
    simpa [r, tripleRow, QMat.zsmul_apply, QMat.unitRow_apply, xy, xz] using
      congrArg (fun r : QRow ℕ => r () x) h
  let R : Bar P S := ⟨r, 3, 0, ⟨(hit 0).integral, (hit 0).cols, ne⟩, by decide⟩
  refine ⟨_, _, _, P.rail_horizontal hx i, P.rail_horizontal hy j, P.rail_horizontal hz k, ?_⟩
  filter_upwards [eventually_ge_atTop 1, R.eventually_wide] with q hq hw
  refine ⟨R.port, R.valid hw ?_, fun hc => ⟨R.charge hw hc, ?_⟩⟩
  · apply Cable.Rep.mono _ hq
    rw [U]
    exact P.rep_mul d₂ (P.rep_mul d₁ (P.line_rep x) (P.line_rep y)) (P.line_rep z)
  · intro n
    have hc' := hc.mono hq
    have hc₀ := hc'.mono zero_le_one
    apply R.kernel (g := g n) hw hc (hc₀.dp S)
    · exact {
        sub := le_rfl
        axes := col
        ray := R.ray
        site := R.site.property
        nonneg := R.pos.le
        sites := fun t _ => (g n t).property
        matched := (hit n).matches col
        depths := fun _ _ => zero_le_one
        total := by norm_num [S, xy, xz, yz, R] }
    · rw [U]
      exact ((P.unit_reader hx _ (gx n) hc').mul (P.unit_reader hy _ (gy n) hc') d₁ hc₀).mul
        (P.unit_reader hz _ (gz n) hc') d₂ hc₀

public theorem horizontalTheory : HorizontalTheory where
  triple hp e := (Stage.mk _ _ _ hp e).triple

end HTriple
end OAI.NumberTheory.BSD.RADCOM.Braid
