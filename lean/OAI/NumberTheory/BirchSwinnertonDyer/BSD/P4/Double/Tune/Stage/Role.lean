module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Ensemble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Rhythm

/-!
# Edge positive roles and arrows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Short Log Response

variable {R : Realization} [R.World] {α : Type} {b : Budget α}
variable {N : Model R} {W : α → AxBlock ℝ Ax} (P : Stage N b W)

namespace Stage
open Note

abbrev Role := ℝ → Note Ax
abbrev part (u : Role) : α → Wrd Ax := fun i => (u (P.c i)).word
abbrev stage (u : Role) := P.strip (P.part u)

/-- A role solely at one axis with known cutoff scale bound. -/
structure Bright (u : Role) : Prop where
  ready : P.Ready (P.part u)
  color : ∃ i : Ax, ∃ δ : ℝ, ∀ c, (u c).word.All (WW.Bleaching i (c + δ))


open Real

lemma bright (i : Ax) (d : ℝ → ℝ) (hd : Bound.Lin b.u (d ∘ P.c.val))
    (bd : ∀ c, ca c ≤ d c ∧ d c ≤ ce c) :
    P.Bright fun c => majors i (d c) := by
  refine ⟨⟨ModelPlan.Valid.ins P.light P.axes P.main.positive (fun _ => i) hd,?_⟩,
    i,log 0.8, fun c => ?_⟩
  · intro j a
    change (C i (d (P.c a))).margin N.cost j ≤ _
    rw [C,WW.margin_ins,Scale.times_apply]
    apply le_trans _ (mul_le_mul_of_nonneg_right P.fee (exp_pos _).le)
    split_ifs
    · rw [mul_comm 2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (N.cost_nonneg _)
      refine (exp_le_exp.mpr (bd _).2).trans ?_
      rw [exp_ce]
      linarith [exp_pos (P.c a)]
    · exact mul_nonneg (mul_nonneg zero_le_two (N.cost_nonneg _)) (exp_pos _).le
  · simpa [majors, C, WW.Bleaching, ca] using (bd c).1

lemma Bright.pad {u : Role} {P : Stage N b W} (h : P.Bright u) :
    P.Bright fun c => 1 * u c := by
  obtain ⟨i,d,w⟩ := h.color
  refine ⟨⟨(ModelPlan.Valid.one _ P.axes).mul h.ready.ok,?_⟩, i,d, by simpa⟩
  intro j a
  change (1 * P.part u a).margin N.cost j ≤ _
  rw [WW.margin_mul,WW.margin_one,zero_add]
  exact h.ready.margin j a


lemma bellOK : P.Bright bell := P.bright _ cb (lin_cb P.c.lin)
  (fun _ => ⟨(ca_lt_cb _).le, ((cb_lt _).trans (lt_ce _)).le⟩)

lemma drumOK : P.Bright drum := P.bright _ cd (lin_cd P.c.lin)
  (fun _ => ⟨((ca_lt _).trans (lt_cd _)).le,(cd_lt_ce _).le⟩)

lemma chimeOK : P.Bright chime := (P.bright _ id P.c.lin
  (fun _ => ⟨(ca_lt _).le,(lt_ce _).le⟩)).pad

lemma echoOK : P.Bright echo := (P.bright _ ce (lin_ce P.c.lin)
  (fun _ => ⟨((ca_lt _).trans (lt_ce _)).le,le_rfl⟩)).pad


def pit (k : Sonde R b W) : Ensemble R k.p where
  S := k.sense
  s := P.t.edge
  c := P.c k.i
  ps := P.panel.on k
  panel := by
    rw [Panel.on_eq]
    simp [Riff.key,panel,Chord.panel,Chord.cut,WKey.scuts,Riff.seam]

    apply Subtype.ext
    simp [seamCut, LegTwist.edgeCut]
    change plate k _ = _
    simp

abbrev place (k : Sonde R b W) := plate k P.high

def Lane (u v : Role) : Prop :=
  ∀ k : Sonde R b W,
    (u (P.c k.i)).Grants (v (P.c k.i)) (Riff.key P.t.edge (P.c k.i)) (0 : STw k.p Ax)

def run {u v} (h : P.Lane u v) : P.stage u ⟶ P.stage v :=
  fun k => (P.pit k).line (P.place k) (h k)

lemma BC : P.Lane bell chime := fun _ => Riff.BC ..
lemma CD : P.Lane chime drum := fun _ => Riff.CD ..
lemma DE : P.Lane drum echo := fun _ => Riff.DE ..
lemma CE : P.Lane chime echo := fun _ => Riff.CE ..
lemma BM : P.Lane bell mix := fun _ => Riff.BM ..
lemma MD : P.Lane mix drum := fun _ => Riff.MD ..

abbrev bcRun := P.run P.BC
abbrev cdRun := P.run P.CD
abbrev deRun := P.run P.DE
abbrev ceRun := P.run P.CE
abbrev bmRun := P.run P.BM
abbrev mdRun := P.run P.MD

lemma square : P.bmRun ≫ P.mdRun = P.bcRun ≫ P.cdRun :=
  funext fun k => (P.pit k).square _

instance : Mono P.mdRun := by
  constructor
  intro Z f g h
  funext k
  have : Mono (P.mdRun k) := (P.pit k).mono _
  exact (cancel_mono (P.mdRun k)).mp (congrFun h k)


abbrev box {u} (h : P.Bright u) : Rig (saw ..) (P.stage u) := h.ready.stripRig

abbrev silence (k : Sonde R b W) {Z} (f : Z ⟶ P.stage echo k) :=
  (P.pit k).mute (echo (P.c k.i)) f

/-- The unary comparator after transport to the joint stage. -/
structure Bridge where
  g : P.stage echo ⟶ P.stage chime
  lift : (P.box P.echoOK).Lift (P.box P.chimeOK) g
  match_mod (k : Sonde R b W) : P.silence k (𝟙 _ - g k ≫ P.ceRun k)

namespace Bridge
variable {P} (f : P.Bridge)

def back := P.deRun ≫ f.g
abbrev remainder := 𝟙 _ - f.back ≫ P.cdRun

lemma diff : ∃ g, g ≫ P.mdRun = f.remainder := by
  have d (k : Sonde R b W) : ∃ m, m ≫ P.mdRun k = f.remainder k := by
    refine (P.pit k).difference (d := 𝟙 _) (c := f.back k) ?_
    change P.silence k (𝟙 _ ≫ P.deRun k - (P.deRun k ≫ f.g k) ≫ P.ceRun k)
    rw [Category.id_comp, Category.assoc]
    have h : P.silence k (P.deRun k ≫ (𝟙 _ - f.g k ≫ P.ceRun k)) :=
      (f.match_mod k).pre (P.deRun k)
    rwa [Preadditive.comp_sub,Category.comp_id] at h
  exact ⟨fun k => (d k).choose, funext fun k => (d k).choose_spec⟩


lemma restrict : ∃ b, b ≫ P.bcRun = P.mdRun ≫ f.back := by
  obtain ⟨d,h⟩ := f.diff
  let c := P.mdRun ≫ f.back
  let m := 𝟙 _ - P.mdRun ≫ d
  have q : m ≫ P.mdRun = c ≫ P.cdRun := by
    unfold m c
    rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,h,
      remainder,Preadditive.comp_sub,Category.comp_id,sub_sub_cancel,Category.assoc P.mdRun]
  have t (k : Sonde R b W) : ∃ b, b ≫ P.bcRun k = c k :=
    (P.pit k).pull ⟨m k, congrFun q k⟩
  exact ⟨fun k => (t k).choose, funext fun k => (t k).choose_spec⟩


lemma retractor (g : P.stage chime ⟶ P.stage bell) (hg : P.bcRun ≫ g = 𝟙 _) :
    ∃ h : P.stage drum ⟶ P.stage mix, P.mdRun ≫ h = 𝟙 _ ∧
      h ≫ P.mdRun = f.remainder + f.back ≫ g ≫ P.bcRun ≫ P.cdRun := by
  obtain ⟨d,hd⟩ := f.diff
  let h := d + f.back ≫ g ≫ P.bmRun
  have eq : h ≫ P.mdRun = f.remainder + f.back ≫ g ≫ P.bcRun ≫ P.cdRun := by
    rw [show h = d + _ from rfl,Preadditive.add_comp,hd,
      Category.assoc,Category.assoc,P.square]
  obtain ⟨b,hb⟩ := f.restrict
  refine ⟨h, ?_,eq⟩
  rw [← cancel_mono P.mdRun,Category.assoc,eq,Category.id_comp,
    remainder,Preadditive.comp_add,Preadditive.comp_sub,Category.comp_id,
    ← Category.assoc P.mdRun,← Category.assoc P.mdRun,← hb,
    Category.assoc,Category.assoc,reassoc_of% hg,sub_add_cancel]

end Bridge
end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
