module
public import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Trim
public import OAI.NumberTheory.HeckeWeil.EN.LandSys
public import OAI.NumberTheory.BSD.RADCOM.C02.LiftAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.LiftBasic
public import OAI.NumberTheory.HeckeWeil.EN.Air

/-!
# Limits and landing into entropy systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Round

open OAI.NumberTheory.HeckeWeil AR Ent G

open Web Ultra Filter Topology OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

variable {s : Scale} {P : Type} {ν : P → ℝ}
  {A B : Reg s}

abbrev I := ULift.{1} ℕ
abbrev U := Ultra.standard

variable {S : ℕ → Sys s ν} {T : ℕ → Stage ν}
  (g : ∀ n, GaussianLift (S n) (T n))

abbrev stage [ResetAPI] (T : ℕ → Stage ν) :=
  Ultra.stage U (fun i => T i.down)

abbrev r := into U (fun i => (g i.down).r)

variable [ResetAPI]

abbrev images (x : ∀ n, (S n).G A) (i : I) := (g i.down).gen (x i.down)
abbrev views (v) (x : ∀ n, (S n).L v A) (i : I) := (g i.down).loc v (x i.down)

def gen (x : ∀ n, (S n).G A) : (stage T).X (r g A) :=
  Classical.epsilon fun p => Lim (images g x) p.val

def loc (v) (x : ∀ n, (S n).L v A) : (stage T).Y v (r g A) :=
  Classical.epsilon fun p => Lim (views g v x) p

lemma loc_eq {v} {x : ∀ n, (S n).L v A} {p : (stage T).Y v (r g A)}
    (h : Lim (views g v x) p) : loc g v x = p :=
  (show Lim (views g v x) (loc g v x) from Classical.epsilon_spec
    (show ∃ q : (stage T).Y v (r g A), Lim (views g v x) q from ⟨p, h⟩)).unique h

lemma loc_lim {v} {x : ∀ n, (S n).L v A} {d : ℝ}
    (hx : ∀ᶠ n in atTop, size (x n)^2 = d) :
    Lim (views g v x) (loc g v x) := by
  have hn : Near U (views g v x) 0 :=
    ⟨√d, (down.eventually hx).mono fun i hi => by
      rw [← hi, Real.sqrt_sq (size_nonneg _)]
      exact ((g i.down).loc_size ..).le⟩
  rw [loc_eq g hn.lim_pt]
  exact hn.lim_pt

variable [StrikeAPI] [DisplAPI.{1}]

lemma gen_lim {x : ∀ n, (S n).G A} {d : ℝ}
    (hx : ∀ᶠ n in atTop, size (x n)^2 = d) :
    Lim (images g x) (gen g x).val := by
  have hn : Near U (images g x) 0 :=
    ⟨√d, (down.eventually hx).mono fun i hi => by
      rw [← hi, Real.sqrt_sq (size_nonneg _)]
      exact ((g i.down).gen_size ..).le⟩
  obtain ⟨z, l, _⟩ := exists_normal_of_normal (R := fun i : I => T i.down)
    (A := r g A) hn (.of_forall fun i => (g i.down).normal _)
  exact Classical.epsilon_spec (p := fun z : (stage T).X _ => Lim _ z.val) ⟨z, l⟩

lemma height {x : ∀ n, (S n).G A} {d : ℝ}
    (hx : ∀ᶠ n in atTop, size (x n)^2 = d) {c : WithTop ℝ}
    (hc : ∀ᶠ n in atTop, (S n).h (x n) ≤ c) :
    (stage T).h (gen g x) ≤ c :=
  stage_le (gen_lim g hx) ((down.eventually hc).mono fun i hi =>
    ((g i.down).height _).trans hi)

omit [ResetAPI] [StrikeAPI] [DisplAPI.{1}] in
lemma anchor_sq (G : ℕ → Geo s) (A : Reg s) (t : ℝ) :
    ∀ᶠ n in atTop, size (anch (G n) A t)^2 = A.rate * t^2 :=
  .of_forall fun n => by rw [anch, size_sq_anchor, (G n).rate_eq]

variable (h : ∀ n, (g n).Persistent)

@[instance_reducible] def base : Anchored s (stage T) where
  r := r g
  gen A t := gen g fun _ => anchor t
  loc v A t := loc g v fun _ => anchor t
  gen_laws := AnchorLaws.in_subweb
    (R := fun A => tightSet (Aux.X U (fun i => (T i.down).toBare) A)) (laws_into le_rfl _ _
    (.of_forall fun i => (h i.down).gen)
    (fun A t _ => gen_lim g (anchor_sq _ A t)))
  loc_laws v := laws_into le_rfl _ _
    (.of_forall fun i => (h i.down).loc v)
    (fun A t _ => loc_lim g (anchor_sq _ A t))
  clean A t _ := (height g (anchor_sq _ A t)
    (.of_forall fun n => (((S n).good A).anchor t).le)).antisymm ((stage T).h_nonneg _)
  solar v A t _ := by
    symm
    apply loc_eq
    refine ((gen_lim g (anchor_sq _ A t)).gR v).congr (.of_forall fun i => ?_)
    exact ((g i.down).solar v _).symm.trans
      (congrArg _ (((S i.down).solar v).anchor t))

omit [ResetAPI] [StrikeAPI] [DisplAPI.{1}] in
lemma emits {F : Frame} {r : Recode (Ent.frame s) F} {W : Web F} {G : Geo s}
    (e : Site G W r) {x : G A} {y : G B} {f : Value A B}
    (h : Emit x f y) : Emits r (e x) f (e y) := by
  rw [Emits, joint, act_seq, act_seq, ← e.tensor, ← e.act, h, e.tensor, inv_act]

def replay : Replay atTop S (base g h) where
  gen := gen g
  loc v := loc g v
  gen_spec {A x d} hx :=
    ⟨(gen_lim g hx).center (.of_forall fun i => Site.center ..),
      tendsto_nhds_unique ((gen_lim g hx).size.pow 2)
        (tendsto_const_nhds.congr' ((down.eventually hx).mono fun i hi =>
          (congrArg (· ^ 2) ((g i.down).gen_size _)).trans hi |>.symm))⟩
  height hx := height g hx
  solar v A x d hx t := by
    have l : Lim (fun i => dil t (images g x i)) (dil t (gen g x)).val :=
      (gen_lim g hx).dilConst _
    exact (loc_eq g ((l.gR v).congr (.of_forall fun i =>
      ((g i.down).gen_dil t _) ▸ ((g i.down).solar ..).symm))).symm
  loc_center hx := (loc_lim g hx).center (.of_forall fun i => Site.center ..)
  loc_dist hx hy hd :=
    tendsto_nhds_unique (((loc_lim g hx).dist (loc_lim g hy)).pow 2)
      (tendsto_const_nhds.congr' ((down.eventually hd).mono fun i hi =>
        (congrArg (· ^ 2) (Site.dist ..)).trans hi |>.symm))
  loc_anchor {v A x t} _ hx :=
    loc_eq g ((loc_lim g (anchor_sq _ A t)).congr
      ((down.eventually hx).mono fun _ hi => congrArg _ hi.symm))
  loc_act k _ _ _ hx hy :=
    loc_eq g (((loc_lim g hx).gact (fun i => (g i.down).r.map k.up)).congr
      ((down.eventually hy).mono fun _ hi => ((congrArg _ hi).trans (Site.act ..)).symm))
  loc_tensor hx hy hz :=
    loc_eq g ((((loc_lim g hx).gten (loc_lim g hy)).gact
      (fun i => (g i.down).r.zip _ _)).congr
      ((down.eventually hz).mono fun _ hi => ((congrArg _ hi).trans (Site.tensor ..)).symm))
  loc_emits hx hy _ he := by
    have l := (loc_lim g hx).gten (loc_lim g hy)
    change Emits (r g) _ _ _
    rw [Emits]
    erw [joint_into]
    exact (l.gact _).eq_of_ae l ((down.eventually he).mono fun _ hi => emits _ hi)

lemma cycle {ok : ℕ → Stage ν → Prop} {final : Stage ν → Prop}
    (hk : Loopable ok final) : Cycle s ok final := by
  intro S h
  choose T ht g hg using h
  exact ⟨stage T, hk U _ down _ (fun i => ht i.down), _, ⟨replay g hg⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Round

namespace OAI.NumberTheory.BSD.RADCOM.C02.Gaussian

open OAI.NumberTheory.HeckeWeil AR Ent G Web Extract

variable {s : Scale} {P : Type} {ν : P → ℝ}
  {A B : Reg s} {T : Stage ν}

section
variable {F : Frame} {W : Web F} {r : Recode (frame s) F}

/-- Writing the anchor data in HW format. -/
@[instance_reducible] def lines {c : ∀ A : Reg s, ℝ → W (r A)}
    (h : AnchorLaws r c (fun _ => True)) : Anchors W r 1 where
  line := c
  zero := h.zero
  center _ _ := h.center _ trivial
  speed A t u := by
    rw [one_mul, ← sq_eq_sq₀ dist_nonneg (by positivity), h.speed _ trivial trivial,
      mul_pow, Real.sq_sqrt (Reg.rate_nonneg A), sq_abs, mul_comm]
  act _ _ := h.act _ trivial
  ten _ _ _ := h.ten _ _ trivial
  control {A B} f t u htu := by
    have k := h.control f trivial trivial htu
    rw [joint, act_seq, act_seq] at k
    exact (act_inv _ _).symm.trans (congrArg _ k)

variable {G : Geo s} (e : Site G W r)

lemma disp (g : Gate (A ×ₑ B) (A ×ₑ B)) (x : G A) (y : G B) :
    g.disp (x ⊗ₑ y) = defect r g ((0 : W F.unit) ⊗ᵍ e x) (e y) := by
  rw [defect, extra, act_seq, act_seq, ← W.dist_act (F.assoc ..), act_inv, act_assoc,
    act_par, act_id, dist_ten_l, joint, act_seq, act_seq, ← W.dist_act (r.zip A B), act_inv,
    ← e.tensor, ← e.act, e.dist]
  rfl

lemma ea (h : AnchorLaws r (fun A t => e (anch G A t)) (fun _ => True)) : EA G where
  bound x f p t := by
    rw [Ent.disp, disp e, disp e]
    exact h.ea _ f p trivial

end

abbrev Full (s : Scale) (T : Stage ν) := Tempered s T (fun _ => True)

/-- Isometric decoding from the stage into a system. -/
structure Read (b : Full s T) (S : Sys s ν) where
  gen : Decode (lines b.gen_laws) S.G
  loc (v) : Decode (lines (b.loc_laws v)) (S.L v)
  solar {A : Reg s} (v) {x : T.X (b.r A)} (hx : (lines b.gen_laws).Fits x) :
    (loc v).get (T.R v x) = S.R v (gen.get x)
  height {A : Reg s} {x : T.X (b.r A)} (hx : (lines b.gen_laws).Fits x) :
    S.h (gen.get x) ≤ T.h x

variable {S : Sys s ν}

lemma Read.gen_size {b : Full s T} (d : Read b S)
    {x : T.X (b.r A)} (hx : (lines b.gen_laws).Fits x) :
    size (d.gen.get x) = size x := by
  rw [d.gen.size hx, inv_one, one_mul]

lemma Read.gen_dil {b : Full s T} (d : Read b S)
    {x : T.X (b.r A)} (hx : (lines b.gen_laws).Fits x) {t : ℝ} (ht : 0 ≤ t) :
    d.gen.get (dil t x) = dil t (d.gen.get x) := by
  have hy := fits_dil hx t
  have p : pair (d.gen.get (dil t x)) (d.gen.get x) = pair (dil t x) x := by
    rw [pair, d.gen_size hx, d.gen_size hy, d.gen.dist hy hx, inv_one, one_mul]
    rfl
  apply eq_of_pair
  · rw [pair_dil_right ht, p, pair_dil_left ht, pair_self, d.gen_size hy, size_dil ht]
    exact le_of_eq (by ring)
  · rw [pair_dil_right ht, p, pair_dil_left ht, pair_self, size_dil ht, d.gen_size hx]
    exact le_of_eq (by ring)

section
variable {u : Upgrade T} (l : Landing s u)

/-- The ambient lift of the landing system. -/
def lift : GaussianLift l.sys u.T where
  toHosting := l.hosting
  height_eq _ := rfl
  normal x := u.normal (l.xx.mem x).1
  refines A n hn := by
    obtain ⟨B, g, h⟩ := u.refine_all (l.r A) n hn
    refine ⟨B, g, fun x => ?_⟩
    obtain ⟨y, _, h⟩ := h _ (l.xx.mem x).1
    exact ⟨y, h⟩
  hn {A} μ hμ hle V z x := by
    obtain ⟨p, h⟩ := l.optim μ hμ hle V z x
    have hp : hn (aug μ l.sys.R l.sys.h V z x) = p :=
      (((l.sys.good A).restrict hμ hle).aug_cost ..).unique
        (fun y => h (l.xx.val y))
    rw [hp]
    exact (((u.T.arith.restrict hμ hle).aug_cost ..).unique h).symm

end

section

variable (u : Upgrade T) (b : Full s T)

@[instance_reducible] def port : Landing s u where
  r := b.r
  gen := lines b.gen_laws
  loc v := lines (b.loc_laws v)
  agree v A _ := b.solar v A trivial
  free A _ := b.clean A trivial

def read : Read b (port u b).sys where
  gen := (port u b).decodeX
  loc := (port u b).decodeY
  solar v _ hx := (port u b).decode_solar v hx
  height hx := (port u b).decode_height hx

lemma landed (h : StepRelays u.step) :
    (port u b).sys.FullEA ∧ (lift (port u b)).Persistent := by
  let l := port u b
  let e := lift l
  have hg : AnchorLaws e.r (fun A t => e.gen (anch _ A t)) (fun _ => True) :=
    (h.gen _ _ b.gen_laws).mono_at trivial (fun _ _ _ => l.xx.val_anchor ..)
  have hx (v) : AnchorLaws e.r (fun A t => e.loc v (anch _ A t)) (fun _ => True) :=
    (h.loc v _ _ (b.loc_laws v)).mono_at trivial (fun _ _ _ => (l.yy v).val_anchor ..)
  exact ⟨⟨ea _ hg, fun v => ea _ (hx v)⟩, hg.smaller (by simp),
    fun v => (hx v).smaller (by simp)⟩

end

variable [RescaleAPI.{1}] [ResetAPI] [TransverseAPI.{1}]
  [RecognitionAPI.{1}] [CutAPI.{1}] [ScoreAPI.{1}] [StrikeAPI] [DisplAPI.{1}]

lemma land {ok final : Stage ν → Prop} (hk : Stable ok)
    (hf : Finishable ok final) (ht : ok T) (htrim : T.Trimmed) (b : Full s T) :
    ∃ (S : Sys s ν) (U : Stage ν), final U ∧ S.FullEA ∧
      ∃ g : GaussianLift S U, g.Persistent ∧ Nonempty (Read b S) := by
  obtain ⟨u, r, h⟩ := Trim.finalUpgrade hk hf ht htrim
  obtain ⟨k, p⟩ := landed u b r
  exact ⟨_, _, h, k, _, p, ⟨read u b⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Gaussian
