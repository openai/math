module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet
public import OAI.NumberTheory.BirchSwinnertonDyer.RelativeTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank

/-!
# Haar and capacity comparison

On finite spaces take the whole space as support. In the torsion
calculation compare defects on measured cycle sequences.

On general spaces a capacity ratio for determinant; see Signal below.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open OAI.NumberTheory.BirchSwinnertonDyer
open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

variable [P.Saturated]

namespace Snap

variable {A B : Ban ℝ P}

theorem rep_const (x : ℝ) : rep (fun _ => x) = std x := by
  rw [rep_sparse]; rfl

theorem tracks (p : A ⟶ B) [Epi p.hom] :
    (obj B).std.Tracks ((obj A).std.push (raw p)) := by
  let f t := h (B.ball 1) ((A.ball (Real.exp t)).image p.hom)
  have w : Tendsto f atTop (𝓝 0) :=
    (Ban.fill_epi_tendsto p zero_lt_one).comp Real.tendsto_exp_atTop
  refine Region.tracks_const (fun _ => f) (fun ε he => ?_) fun i => ?_
  · obtain ⟨t,k⟩ := (w.eventually (ge_mem_nhds he)).exists
    exact ⟨t,fun _ => k⟩
  · funext t
    rw [Profile.gap,Obj.std_apply,Profile.ball_apply,Real.exp_zero]
    rfl

theorem projects (p : A ⟶ B) [Epi p.hom] : (raw p).Projects := by
  intro _ _
  refine ⟨fun h => ?_, (tracks p).level_sparse⟩
  obtain ⟨_,l,rfl⟩ := Region.push_level.mp h
  exact (direct p).preserves l

omit [P.Saturated] in
theorem strict (S : A.Space) : (raw S.ι).Strict :=
  Raw.Isometric.strict (fun _ _ _ => rfl)

theorem L_finite (f : A ⟶ A) [IsIso f] (hf : A.Finite) :
    L f = logDet f.hom := by
  apply std_inj
  have p := read_subexp hf
  rw [L_std (.finite_source hf),rlog_full p,← rep_const]
  have : IsIso (raw f).germ := inferInstanceAs (IsIso (read.map f))
  exact glog_raw p (iso_projects f) (fun _ => hf.lc.isLogDet f.hom)

open CategoryTheory.Limits

theorem ses_image {S : A.Space} (hA : A.Finite) (hB : B.Finite)
    (p : A ⟶ B) [Epi p.hom] (hS : S.sub = kernelSubobject p.hom) :
    LC.SES S.ι.hom p.hom := by
  have g := (Ban.Space.image_ι S).trans hS
  exact hA.lc.ses hB.lc ⟨⟨Subobject.image_le_kernel_iff.mp g.le,
    (ShortComplex.exact_iff_image_eq_kernel _).mpr g⟩,inferInstance,inferInstance⟩

theorem seq_ses {S : A.Space} {p : A ⟶ B} (h : LC.SES S.ι.hom p.hom) :
    SeqOK (read.map S.ι) (read.map p) := by
  have := h.epi
  have e : Ban.ker p = S :=
    Ban.Space.ext (((ShortComplex.exact_iff_image_eq_kernel _).mp
      h.shortExact.exact).symm.trans S.image_ι)
  exact Raw.seqOK (strict S) (projects p) (fun _ => e.trans S.range_ι.symm)

abbrev bias (A : Ban ℝ P) := offset (obj A)

theorem law_ses {S : A.Space} {p : A ⟶ B} (h : LC.SES S.ι.hom p.hom) :
    defect (read.map S.ι) (read.map p) =
      std ((haarDet P).ses S.ι.hom p.hom) + bias A - (bias B + bias S.obj) := by
  have := h.epi
  have : ∀ i, Epi (raw p i).hom := fun _ => h.epi
  rw [← rep_const]
  exact defect_raw (read_subexp (Ban.finite_iff_lc.mpr h.left))
    (read_subexp (Ban.finite_iff_lc.mpr h.mid))
    (read_subexp (Ban.finite_iff_lc.mpr h.right))
    (strict S) (projects p) (seq_ses h) (fun _ => isDefect h)

open Paired

variable (X : Duo P)

abbrev cycles (k) := Ban.ker (edge X k)

abbrev q (k) : st X.R k ⟶ (cycles X k.bar).obj :=
  Ban.kerLift _ _ (edge_sq X k)

theorem q_ι (k) : q X k ≫ (cycles X k.bar).ι = edge X k := Ban.kerLift_ι ..

variable {X}

theorem epi_q (a : Acyclic X) (k) : Epi (q X k).hom := by
  refine (Ban.exact_iff_epi_kerLift _ _ (congrArg Ban.Hom.hom (edge_sq X k))).mp ?_
  rcases k.cases with rfl|rfl
  · exact (acyclic_iff_differential X).mp a 0
  · exact (acyclic_iff_differential X).mp a 1

theorem st_finite {R : RR P} (l : ∀ i, (R i).Finite) (k) : (st R k).Finite :=
  (l _).prod (l _)

theorem seq_cycle (a : Acyclic X) (l : ∀ i, (X.R i).Finite) (k) :
    LC.SES (cycles X k).ι.hom (q X k).hom := by
  have := epi_q a k
  refine ses_image (st_finite l k) ((cycles X k.bar).finite (st_finite l _)) _ ?_
  rw [← kernelSubobject_comp_mono _ (cycles X k.bar).ι.hom]
  exact congrArg (fun f => kernelSubobject f.hom) (q_ι X k).symm

abbrev delta (X : Duo P) (k) := (haarDet P).ses (cycles X k).ι.hom (q X k).hom

abbrev shift (R : RR P) := bias (st R 0) - bias (st R 1)

theorem trace_finite (a : Acyclic X) (l : ∀ i, (X.R i).Finite) :
    trace (D X) - shift X.R = std (delta X 0 - delta X 1) := by
  have p : Live X := ⟨TrimPair.finite l,a⟩
  have h (k) : read.map (q X k) ≫ read.map (cycles X k.bar).ι = read.map (edge X k) := by
    rw [← read.map_comp,q_ι]
  rw [map_sub, trace_rule (Y := space X.R)
    (fun k => seq_ses (seq_cycle a l k)) h (fun k => read_subexp (st_finite l k))
    p.good.clean]
  rw [alt,law_ses (seq_cycle a l 0),law_ses (seq_cycle a l 1)]
  dsimp only [delta, shift]
  rw [show bias (cycles X (Idx.bar 0)).obj = bias (cycles X 1).obj from rfl,
    show bias (cycles X (Idx.bar 1)).obj = bias (cycles X 0).obj from rfl]
  abel

abbrev there (X : Duo P) := X.map (Ban.forget ℝ P)

abbrev sums (X : Duo P) : Sums (there X).R :=
  fun i => (Ban.sums X.R i).image (Ban.forget ℝ P)

abbrev cx (X : Duo P) := (there X).complex' (sums X)

omit [P.Saturated] in
theorem cx_d (X : Duo P) (i) :
    (differential X i).hom = (cx X).d i (i+1) :=
  (X.blocks.map_d (Ban.forget ℝ P) (Ban.sums X.R) i).trans
    ((there X).complex'_d (sums X) i).symm

theorem haar_cycle (a : Acyclic X) (l : ∀ i, (X.R i).Finite) :
    LC.StrictAcyclic (cx X) ∧ (haarDet P).torsion (cx X) = delta X 0 - delta X 1 := by
  have f : (q X 0).hom ≫ (cycles X 1).ι.hom = (cx X).d 0 1 :=
    (congrArg Ban.Hom.hom (q_ι X 0)).trans (cx_d X 0)
  have g : (q X 1).hom ≫ (cycles X 0).ι.hom = (cx X).d 1 0 :=
    (congrArg Ban.Hom.hom (q_ι X 1)).trans (cx_d X 1)
  exact ⟨.of_ses₂ _ (seq_cycle a l 0) (seq_cycle a l 1) f g,
    (haarDet P).torsion_eq _ (seq_cycle a l 0) (seq_cycle a l 1) f g⟩

theorem trace_haar (a : Acyclic X) (l : ∀ i, (X.R i).Finite) :
    trace (D X) - shift X.R = std ((haarDet P).torsion (cx X)) := by
  rw [trace_finite a l, (haar_cycle a l).2]

theorem rel_there (a : Acyclic X) (l : ∀ i, (X.R i).Finite) :
    (haarDet P).rel (there X) = (haarDet P).torsion (cx X) -
      (haarDet P).torsion (cx (reference X.R)) :=
  (haarDet P).rel_eq_sub (there X)
    ((haar_cycle a l).1.of_iso ((there X).changeSums (sums X) (Paired.std _)))
    (fun i => (l i).lc) (sums X)

theorem τ_haar (a : Acyclic X) (l : ∀ i, (X.R i).Finite) :
    τ X = (haarDet P).rel (there X) := by
  apply std_inj
  have p : Live X := ⟨TrimPair.finite l,a⟩
  rw [rel_there a l,map_sub,← trace_haar a l,
    ← trace_haar (acyclic_reference X.R) l,D_base,p.score]
  change _ = _ - (_ - shift X.R)
  rw [sub_sub_sub_cancel_right]
  exact relative_full p.good (fun k => read_subexp (st_finite l k))

end Snap

open Paired

theorem L_eq_logDet {𝕜 : Type} [RCLike 𝕜] {X : Ban 𝕜 P} (f : X ⟶ X) [IsIso f]
    (h : X.Finite) : L f = logDet f.hom :=
  Snap.L_finite f.real h

theorem τ_eq_haar {𝕜 : Type} [RCLike 𝕜] (X : Pair (Ban 𝕜 P) (ZMod 2))
    (lanes : ∀ i, (X.R i).Finite) (h : Acyclic X) :
    τ X = (haarDet P).rel (X.map (Ban.forget 𝕜 P)) :=
  Snap.τ_haar (X := X.map (Ban.forgetReal 𝕜 P)) h lanes

namespace Signal


variable {K X Y : Obj G P} {j : Raw K X} {a : G.I → ℝ}

abbrev cost (r : Raw Y X) (a : G.I → ℝ) (i : G.I) : ℝ :=
  (ocost (r i) (a i)).toReal

theorem volume_image (e : j.Isometric) (p : SubexpRank K) (h : Rate a (-3) (-2))
    {r : Raw Y X} {b : Elt Y ⟶ Elt K} (d : Direct r (b ≫ j.germ)) (q : Covers b) :
    vol (push b (disc Y 0)) - vol (Disc K a narrow) = rep (cost r a) := by
  have te (t : Dial G narrow) : (Y.std.push r).pack t.warp =
      (t.ball Y (slope G 0)).image r :=
    Pack.ext fun i => by
      change _ = (Y.std i (0*i.T+t.warp i)).image _
      rw [zero_mul,zero_add]; rfl
  have im (t) : j.germ '' push b (disc Y 0) t = (b ≫ j.germ) '' (disc Y 0 t) :=
    (Set.image_comp ..).symm
  refine (calibrated p e (Y.std.push r) ?_ ?_ h (by norm_num)
    ((disc_buffer Y 0).push q)).trans (congrArg rep (funext fun i => ?_))
  · intro t
    rw [te,im]
    exact (((rate G 0).shows_ball Y t).mono (disc_buffer Y 0).step).image d
  · intro t
    rw [te,im]
    refine Pack.Lifts.image (fun _ h => (rate G 0).lifts_ball Y t ?_) d
    simpa [disc] using (disc_buffer Y 0).step h
  · simp [cost,Ban.ocost_eq,Profile.gap]

theorem rlog_cost (e : j.Isometric) (h : Rate a (-3) (-2))
    {f : Elt X ⟶ Elt X} [IsIso f] {p : Raw X X}
    (w : Pane j.germ f) (df : Direct p f)
    {r : Raw Y X} {b : Elt Y ⟶ Elt K} (d : Direct r (b ≫ j.germ)) (q : Covers b) :
    rep (fun i => cost (r.comp p) a i - cost r a i) = rlog f := by
  obtain ⟨g,c⟩ := w.lift
  have := w.iso c
  have D : Direct (r.comp p) ((b ≫ g) ≫ j.germ) := by
    rw [Category.assoc, ← c, ← Category.assoc]
    exact d.comp df
  rw [rep_sub, ← volume_image e w.subexp h D (q.comp (covers_iso g)),
    ← volume_image e w.subexp h d q,
    sub_sub_sub_cancel_right, rlog_eq w c,
    glog_eq w.subexp.finiteSpace g (((disc_buffer Y 0).push q).belt),push_comp]

abbrev signal (j : Raw K X) (u : Raw X X) : Raw (X.prod K) X :=
  ⟨fun i => Ban.desc (u i) (j i)⟩

theorem ratio (e : j.Isometric) (h : Rate a (-3) (-2))
    {f : Elt X ⟶ Elt X} [IsIso f] {p u : Raw X X}
    (w : Pane j.germ f) (df : Direct p f)
    (du : Direct u (𝟙 (Elt X) - inv f)) :
    rep (fun i => cost ((signal j u).comp p) a i - cost (signal j u) a i) =
      rlog f := by
  obtain ⟨k,t⟩ := e.strict.reflects.lift (𝟙 (Elt X) - inv f) (by
    intro ξ
    simpa using w.sub (inv f ξ))
  let b := descProd k (𝟙 (Elt K))
  refine rlog_cost (b := b) e h w df ?_ ?_
  · rw [show b ≫ j.germ = descProd (𝟙 (Elt X) - inv f) j.germ by
      ext ξ; simp [b,← t]]
    have z := ((direct_fst (Y := K)).comp du).add ((direct_snd (X := X)).comp e.strict.direct)
    exact z
  · exact fun _ _ l => ⟨_,l.map inr,by simp [b]⟩

end Signal

open Snap Signal _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

private theorem ratio_snap {X : Ban ℝ P} {f : X ⟶ X} [IsIso f] (hf : Trim (f - 𝟙 X))
    {S : Foot (family X)} (w : Pane (shot.inc S.fence 0) (read.map f))
    {a : Snap.I → ℝ} (h : Rate a (-3) (-2)) :
    let k (n) := (S.space () n).ι
    let u (n) := a ⟨n,n⟩
    Tendsto (fun n =>
          (ocost (Ban.desc (𝟙 X - inv f) (k n) ≫ f) (u n)).toReal -
          (ocost (Ban.desc (𝟙 X - inv f) (k n)) (u n)).toReal) atTop (𝓝 (L f)) := by
  have d : Direct (X := Snap.obj X) (Y := Snap.obj X) (Snap.raw (𝟙 X - inv f)) (𝟙 _ - inv (read.map f)) := by
    rw [← Snap.read.map_inv,← Snap.read.map_id,← Snap.read.map_sub]
    exact direct _
  have v := ratio (X := obj X) (shot.isometric S.isometric 0) h w (direct f) d
  rw [rep_sparse] at v
  intro k u
  rw [← seq_std,Snap.L_std hf]
  exact v

theorem L_comparison {X : Ban ℝ P} {f : X ⟶ X} [IsIso f] (hf : Trim (f - 𝟙 X)) :
    let t (n : ℕ) : ℝ := 2*2^n
    ∃ (p : Envelope) (K : ℕ → Ban ℝ P) (k : ∀ n, K n ⟶ X),
      (∀ n, (K n).rank ≤ ENNReal.ofReal (p n)) ∧
      (∀ n, ocost (k n) 0 = 0) ∧
      ∀ (u : ℕ → ℝ), (∀ n, u n ∈ Set.Icc (t n) (t n + Real.log 2)) →
        Tendsto (fun n =>
          (ocost (Ban.desc (𝟙 X - inv f) (k n) ≫ f) (-u n)).toReal -
          (ocost (Ban.desc (𝟙 X - inv f) (k n)) (-u n)).toReal) atTop (𝓝 (L f)) := by
  intro t
  obtain ⟨S,w⟩ := (pane hf).exists
  obtain ⟨p,b⟩ := S.bound
  refine ⟨p,_,fun n => (S.space () n).ι,b (),?_,?_⟩
  · intro n
    rw [Ban.ocost_preimage,Real.exp_zero]
    exact h_self _
  · intro u hu
    have v (i : Snap.I) : -3*i.T ≤ -u i.n ∧ -u i.n ≤ -2*i.T := by
      obtain ⟨l,r⟩ := hu i.n
      change 2*i.T ≤ _ at l
      change _ ≤ 2*i.T + _ at r
      constructor <;> linarith [i.one_le_T,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact ratio_snap hf w (a := fun i => -u i.n) ⟨
      fun h => .of_forall fun i => (mul_le_mul_of_nonneg_right h.le i.T_pos.le).trans (v i).1,
      fun h => .of_forall fun i => (v i).2.trans (mul_le_mul_of_nonneg_right h.le i.T_pos.le)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
