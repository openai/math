module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Gather

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Simple

/-!
# Convex motion of scored readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)
variable {J : Type} [Finite J] {w : Weight J}

abbrev Mount.tm (a : Mount A) (x : Pose A) := fun i => x.time (a.i.slot.symm i)

abbrev Mount.pose (a : Mount A) (x : Pose A) : Mount x.bundle :=
  a.retime _ _ (a.tm x) fun i => congrArg _ (a.i.slot.symm_apply_apply i)

lemma tm_center (a : Mount A) {x : J → Pose A}
    (h : Pose.Centered w x) :
    a.X.time = w.bary (fun j => a.tm (x j)) := by
  funext i
  rw [Weight.bary_apply]
  have t := (a.j.time i).symm.trans (h.time _)
  rw [a.slot] at t
  exact t

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Config)
open Tensor (Format)

lemma Env.bare_blend [Finite L] {x : J → Pose A} {y : J → Pose B} {z : J → TagPose T}
    (hx : Pose.Centered w x) (hy : Pose.Centered w y) (hz : TagPose.Centered w z)
    {f : Entries F L A B T} (h : Valid e.p A B T f)
    (k : ∀ j, Valid e.p (x j).bundle (y j).bundle (z j).toTag f) :
    e.q.Blend w (e.bare A B T f) (fun j => e.bare (x j).bundle (y j).bundle (z j).toTag f) := by
  obtain ⟨S,Q,o,c,hc,hz1,hz0⟩ := hz.sites
  have hc0 : Q.LocalSum T.score :=
    (Tags.sum_local Q _ (fun j => (hc j).mul (w j))).congr fun i => (hz.score i).symm
  let a := Mount.any A
  let b := Mount.any B
  let P : Moving R N L :=
    ⟨e.mp a, e.mp b, S, T.Val, Q, o, fun l t => e.link a b (f l t)⟩
  let p : J → P.Positions := fun j => (a.tm (x j), b.tm (y j), c j, (z j).score)
  let v : P.Positions :=
    (a.X.time, b.X.time, fun i => w.bary fun j => c j i, T.score)
  have eq : v = w.bary p := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [v, p, Weight.bary_fst, Weight.bary_snd]
    · exact tm_center a hx
    · exact tm_center b hy
    · funext i; rw [Weight.bary_apply]
    · funext i; rw [Weight.bary_apply]; exact hz.score i
  have kp (j) : P.Valid g (p j) := by
    have t := e.legal (a.pose _) (b.pose _) (k j)
    exact ⟨t.source,t.target,hc j,t.runs⟩
  have kv : P.Valid g v :=
    let t := e.legal a b h
    ⟨t.source,t.target,hc0,t.runs⟩
  refine (e.q.blend_moving w P p kp eq kv).mono ?_ ?_
  · rw [e.mounted a b h, token, hz0]
    exact le_rfl
  · intro j
    rw [e.mounted (a.pose _) (b.pose _) (k j), token,
      show (z j).toTag.fmt = _ from hz1 j]
    exact le_rfl

lemma center_pair {x : J → TagPose T} {y : J → TagPose U}
    (hx : TagPose.Centered w x) (hy : TagPose.Centered w y) :
    TagPose.Centered w (fun j => (x j).pair (y j)) := by
  constructor
  · intro i
    change _ + _ = w.bary _
    rw [hx.score, hy.score]
    exact (w.bary_add (fun j => (x j).score i.1) (fun j => (y j).score i.2)).symm
  obtain ⟨S,Q,a,z,h,q,p⟩ := hx.sites
  obtain ⟨S',Q',a',z',h',q',p'⟩ := hy.sites
  refine ⟨_,(Q.map Sum.inl).prod (Q'.map Sum.inr), Sum.elim a a',
    fun j => Sum.elim (z j) (z' j),
    fun j => ((h j).map _).prod ((h' j).map _), ?_,?_⟩
  · intro j
    change (x j).fmt.prod (y j).fmt = _
    rw [q, q']
    ext; simp [Sum.forall]
  · change T.fmt.prod U.fmt = _
    rw [p,p']
    ext; simp [Sum.forall]

lemma site [Nontrivial N] (x : Book N) :
    ∃ (a : Apt N) (p : Plane), a.site p = x := by
  obtain ⟨_ | ⟨i,r,h⟩,t⟩ := x
  · obtain ⟨i,j,h⟩ := exists_pair_ne N
    exact ⟨⟨i,j,h⟩, ⟨0,t⟩, Prod.ext (Apt.star_zero _) rfl⟩
  · obtain ⟨j,k⟩ := exists_ne i
    exact ⟨⟨j,i,k⟩, ⟨r,t⟩, by simp [Apt.site,Apt.star,RayStar.ray,h,h.not_gt]⟩

lemma Env.fixed [Finite L] [Nontrivial N] (w : Weight J)
    (x : Trial (RayStar N) g L) :
    e.q.Blend w (e.q.ofTrial x) (fun _ => e.q.ofTrial x) := by
  choose a c hc using (site (N := N))
  let P : Moving R N L := ⟨x.A,x.B,Book N,x.I,x.F,a,x.f⟩
  let v : P.Positions := (x.A.time,x.B.time,c,x.s)
  have k : P.Valid g v := x.legal
  have eq : P.eval e.q v = e.q.ofTrial x := by
    have he : v.format P.F P.a = x.F := by
      change x.F.map (fun i => (a i).site (c i)) = _
      ext; simp [hc]
    rw [Moving.eval, he]
    exact e.q.token_eq x.legal
  rw [← eq]
  exact e.q.blend_moving w P _ (fun _ => k) (w.bary_const v).symm k

abbrev Ink.pose (p : Ink N A) (x : Pose A) (z : TagPose p.tag) : Ink N x.bundle :=
  ⟨z.toTag,p.ink⟩

def partialFee (u : Finset A.Slot) (x : Pose A) (n) (r : A.Row n) :=
  ∑ i ∈ u, (x.scores i).val n (A.tuple n r i)

namespace Env

variable [Nontrivial N] {δ : ℝ}
variable {x : J → Pose A} {y : J → Pose B}

lemma apt_center {I : Type} [Finite I] (v : J → I → ℝ) (t : ℝ)
    (u : J → ℝ) (h : t = w.bary u) :
    TagPose.Centered (T := .single (0,t) (fun i => w.bary fun j => v j i)) (N := N)
      w (fun j => ⟨.single (0,u j),v j,.single ..⟩) := by
  obtain ⟨a,_,_⟩ := site (N := N) 0
  let L : ℝ →ₗ[ℝ] Plane :=
    { toFun := fun s => ⟨0,s⟩
      map_add' := by intros; apply Complex.ext <;> simp
      map_smul' := by intros; apply Complex.ext <;> simp }
  have hs s : a.site (L s) = (0,s) := Prod.ext (Apt.star_zero _) rfl
  refine ⟨fun _ => rfl, Unit, .single (), fun _ => a, fun j _ => L (u j),
    fun _ => .single .., ?_,?_⟩
  · intro j; ext; simp [hs]; exact imp_congr eq_comm Iff.rfl
  · change Format.single (0,t) =
      (Format.single ()).map (fun _ => a.site (w.bary fun j => L (u j)))
    rw [← w.bary_map, ← h]
    ext; simp [hs]; exact imp_congr eq_comm Iff.rfl

lemma moving_parts (hx : Pose.Centered w x) (u : Finset A.Slot) (hδ : 0 < δ) :
    ∃ (p : Ink N A) (z : J → TagPose p.tag),
      p.Permit e ∧ TagPose.Centered w z ∧
      ∀ j, (p.pose (x j) (z j)).Permit e ∧
        ∀ᶠ n in s.U, ∀ r, (p.pose (x j) (z j)).fee n r ≤ partialFee u (x j) n r ∧
          partialFee u (x j) n r ≤ (p.pose (x j) (z j)).fee n r + δ := by
  induction u using Finset.induction_on generalizing δ with
  | empty =>
    refine ⟨.blank _, fun _ => .current _, Ink.blank_permit _, ?_,
      fun _ => ⟨Ink.blank_permit _, .of_forall fun _ _ => ?_⟩⟩
    · refine ⟨fun _ => (w.bary_const (0:ℝ)).symm, Empty,.triv,
        Empty.elim,fun _ => Empty.elim, fun _ => .const _,?_,?_⟩
      · intro; ext; simp [Ink.blank, Format.triv]
      · ext; simp [Ink.blank, Format.triv]
    · rw [partialFee, Finset.sum_empty]; exact ⟨le_rfl,add_nonneg le_rfl hδ.le⟩
  | insert i u h ih =>
    obtain ⟨p,z,hp,hz,k⟩ := ih (half_pos hδ)
    obtain ⟨b⟩ := exists_bins (fun j => (x j).scores i) (half_pos hδ)
    let v := fun l => w.bary fun j => b.lo j l
    let q : Ink N A := .slot _ i v b.color
    let y (j) : TagPose q.tag := ⟨.single (0,(x j).time i), b.lo j, .single ..⟩
    have hy : TagPose.Centered w y := apt_center _ _ _ (hx.time i)
    have hq : q.Permit e := Ink.slot_permit ..
    have hq' (j) : (q.pose (x j) (y j)).Permit e :=
      Ink.slot_permit (A := (x j).bundle) i (b.lo j) b.color
    refine ⟨q.add p, fun j => (y j).pair (z j), hq.add hp,
      center_pair hy hz, fun j => ⟨(hq' j).add (k j).1,?_⟩⟩
    filter_upwards [b.good j,(k j).2] with n hn kn r
    rw [partialFee, Finset.sum_insert h]
    have g := hn (A.tuple n r i)
    refine ⟨add_le_add g.1 (kn r).1, (add_le_add g.2 (kn r).2).trans_eq ?_⟩
    rw [add_add_add_comm _ (δ/2), add_halves]

lemma moving_fine (hx : Pose.Centered w x) (hδ : 0 < δ) :
    ∃ (p : Ink N A) (z : J → TagPose p.tag),
      p.Fine e δ ∧ TagPose.Centered w z ∧ ∀ j, (p.pose (x j) (z j)).Fine e δ := by
  let := Fintype.ofFinite A.Slot
  obtain ⟨p,z,hp,hz,k⟩ := e.moving_parts hx Finset.univ hδ
  have eq : ∀ᶠ n in s.U, ∀ r, A.score n r =
      w.bary fun j => partialFee Finset.univ (x j) n r := by
    filter_upwards [eventually_all.mpr hx.score] with n h r
    unfold Bundle.score
    simp_rw [fun i => h i (A.tuple n r i)]
    rw [flip_finsum]
    refine finsum_congr fun j => ?_
    rw [finsum_eq_sum_of_fintype,smul_eq_mul,← Finset.mul_sum]
    rfl
  have fee n r : p.fee n r = w.bary fun j => (p.pose (x j) (z j)).fee n r := hz.score _
  have ver (j n r) : (x j).bundle.score n r = partialFee Finset.univ (x j) n r := by
    exact finsum_eq_sum_of_fintype (fun i : A.Slot => (x j).scores i |>.val n (A.tuple n r i))

  have verts (j) : (p.pose (x j) (z j)).Fine e δ :=
    ⟨(k j).1, (k j).2.mono (fun n h r => (h r).1.trans_eq (ver j n r).symm),
      (k j).2.mono (fun n h r => (ver j n r).trans_le (h r).2)⟩
  have all := eventually_all.mpr (fun j => (k j).2)
  refine ⟨p,z,⟨hp,?_,?_⟩,hz,verts⟩
  · filter_upwards [all,eq] with n a t r
    rw [fee,t]
    exact w.bary_mono fun j => (a j r).1
  · filter_upwards [all,eq] with n a t r
    rw [t,fee, ← w.bary_const δ, ← w.bary_add]
    exact w.bary_mono fun j => (a j r).2

variable [Finite L]

lemma read_blend {z : J → TagPose T}
    (hx : Pose.Centered w x) (hy : Pose.Centered w y) (hz : TagPose.Centered w z)
    {f : Entries F L A B T} (h : Valid e.p A B T f)
    (k : ∀ j, Valid e.p (x j).bundle (y j).bundle (z j).toTag f) :
    e.q.Blend w (e.reader.read A B T f)
      (fun j => e.reader.read (x j).bundle (y j).bundle (z j).toTag f) := by
  refine Scene.Blend.of_shift fun ε he => ?_
  obtain ⟨p,_,fp,hp,u⟩ := e.moving_fine hx (half_pos he)
  obtain ⟨q,_,fq,hq,v⟩ := e.moving_fine hy (half_pos he)
  refine (e.bare_blend hx hy (center_pair hp (center_pair hz hq))
    (e.valid h fp.toPermit fq.toPermit)
    (fun j => e.valid (k j) (u j).toPermit (v j).toPermit)).mono ?_ ?_
  · rw [Probe.shift_le_iff, EReal.coe_neg,neg_neg]
    have t := e.upper h fp fq
    rw [add_halves] at t
    exact t
  · exact fun j => e.lower (A := (x j).bundle) (B := (y j).bundle)
      (T := (z j).toTag) (f := f) (u j) (v j)

lemma eval_blend {z : Probe e.q.data L} {v}
    (k : e.q.Blend w z v) (bg) :
    z.eval bg ≤ w.ebary fun j => (v j).eval bg := by
  obtain ⟨x,hx⟩ := e.choose_bg bg
  simp_rw [hx]
  exact (k.mul (e.fixed w x)).price e.book

end Env

variable (d : ℝ)

def liftRoute (i : Route A B) : Route (A.vert d) (B.vert d) :=
  { i with time := fun _ => congrArg (· + d) (i.time _) }

def liftPair (A B : Bundle s) :
    Route ((A ⊗ᵦ B).vert d) (A.vert d ⊗ᵦ B.vert d) :=
  { Route.refl (A.vert d ⊗ᵦ B.vert d) with time := by rintro (_|_) <;> rfl }

lemma lift_runs {p : Budget s F} {f} (h : Runs p A B f) :
    Runs p (A.vert d) (B.vert d) f := by
  induction h with
  | forward a w => exact .forward ⟨a.grade,a.adm⟩ fun i j => add_le_add_left (w i j) _
  | zero h => exact .zero h
  | add _ _ ih jh => exact ih.add jh
  | tensor _ _ ih jh => exact (ih.tensor jh).pull (liftPair ..) (liftPair ..)
  | seq _ _ ih jh => exact ih.seq jh
  | pull _ i j ih => exact ih.pull (liftRoute d i) (liftRoute d j)
  | congr _ h ih => exact ih.congr h

abbrev liftMount (a : Mount A) : Mount (A.vert d) :=
  a.retime _ _ (fun i => a.X.time i + d) (fun _ => congrArg (· + d) (a.i.time _))

lemma Env.bare_vert [Finite L] {f : Entries F L A B T} (h : Valid e.p A B T f)
    (z : TagPose T) (hf : z.fmt = T.fmt.map (higher d)) (hg : z.score = T.score) :
    e.q.vert d (e.bare A B T f) = e.bare (A.vert d) (B.vert d) z.toTag f := by
  have k : Valid e.p (A.vert d) (B.vert d) z.toTag f :=
    ⟨h.grade, fun _ _ => lift_runs d (h.runs ..)⟩
  rw [e.mounted (liftMount d (.any _)) (liftMount d (.any _)) k,
    e.mounted (.any _) (.any _) h, token, token, e.q.vert_token (e.legal _ _ h),
    ← hf, ← hg]
  unfold Ports.mapTime
  rw [Ports.vectors_eq, Ports.vectors_eq]

abbrev rise (p : Ink N A) : Ink N (A.vert d) := ⟨p.tag.map (higher d),p.ink⟩

lemma lift_fine {δ : ℝ} {p : Ink N A} (h : p.Fine e δ) :
    (rise d p).Fine e δ where
  runs _ := lift_runs d (h.runs _)
  free := by
    refine Eq.trans_le (e.bare_vert d h.valid
      ⟨_,_,(rise d p).raw.ok⟩ rfl rfl).symm ?_
    exact (e.q.vert_mono _ h.free).trans_eq (e.q.vert_one _)
  on w a := by
    have ha : A.On (w.image (higher (-d))) := fun i =>
      Finset.mem_image.mpr ⟨_,a i, Prod.ext rfl (by
        change (A.time i + d) + -d = _
        simp)⟩
    intro x hx i j
    apply (Trial.map_vert ..).mpr
    refine h.on _ ha ?_ i j
    simp only [Finset.mem_image]
    rintro ⟨y,hy,k⟩
    have t₁ := congrArg Prod.fst k; have t₂ := congrArg Prod.snd k
    have t : y = x := Prod.ext t₁ (add_right_cancel (show y.2 + -d = x.2 + -d from t₂))
    exact hx (t ▸ hy)
  low := h.low
  gap := h.gap

lemma Env.read_vert [Finite L] {f : Entries F L A B T} (h : Valid e.p A B T f)
    (k : Valid e.p (A.vert d) (B.vert d) (T.map (higher d)) f) :
    e.reader.read (A.vert d) (B.vert d) (T.map (higher d)) f =
    e.q.vert d (e.reader.read A B T f) := by
  refine approx_eq fun ε he => ?_
  obtain ⟨p,a⟩ := Ink.exists_fine e A (half_pos he)
  obtain ⟨q,b⟩ := Ink.exists_fine e B (half_pos he)
  let z := dye (rise d p) (rise d q) (T.map (higher d))
  have eq : e.q.vert d (e.swatch p q T f) =
      e.swatch (rise d p) (rise d q) (T.map (higher d)) f := by
    refine e.bare_vert d (e.valid h a.toPermit b.toPermit) ⟨_,_,z.ok⟩ ?_ rfl
    ext; simp [z, dye, rise, forall_and]
  have u := lift_fine e d a
  have v := lift_fine e d b
  rw [← add_halves ε]
  refine ⟨(e.upper k u v).trans (Probe.shift_mono
    (eq.symm.trans_le (e.q.vert_mono d (e.lower a b))) le_rfl), ?_⟩
  refine (e.q.vert_mono d (e.upper h a b)).trans ?_
  rw [e.q.vert_shift, eq]
  exact Probe.shift_mono (e.lower u v) le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
