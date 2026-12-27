module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet

open _root_.CategoryTheory CategoryTheory SharedCat Filter Topology
attribute [local instance 2000] Preorder.smallCategory

/-- Ramp generator. The coefficient is clipped to be nonnegative. -/
inductive Generator
  | left (cell : Cell) (depth : ℝ)
  | right (cell : Cell) (depth : ℝ)

@[simp] def Generator.drop : Generator → Pole × Pole
  | .left c a => (a⁺ • c.pole, 0)
  | .right c a => (0, a⁺ • c.pole)

lemma Generator.nonneg (g : Generator) : 0 ≤ g.drop := by
  cases g with
  | left c a => exact ⟨smul_nonneg (posPart_nonneg _) c.pole_nonneg, le_rfl⟩
  | right c a => exact ⟨le_rfl, smul_nonneg (posPart_nonneg _) c.pole_nonneg⟩

@[simp] def Generator.swap : Generator → Generator
  | .left c a => .right c a
  | .right c a => .left c a

@[simp] lemma Generator.drop_swap (g : Generator) : g.swap.drop = g.drop.swap := by
  cases g <;> rfl

inductive Reading
  | atom (g : Generator)
  | inf (e e' : Reading)
  | cap (e e' : Reading)


@[simp] def Reading.depth : Reading → ℕ
  | .atom _ => 0
  | .inf e e' => max e.depth e'.depth
  | .cap e e' => max e.depth e'.depth + 1

@[simp] def Reading.term : Reading → Term Generator
  | .atom g => .atom g
  | .inf e e' => .inf e.term e'.term
  | .cap e e' => .inf (.add e.term e'.term) (.const 1)

@[simp] def Reading.swap : Reading → Reading
  | .atom g => .atom g.swap
  | .inf e e' => .inf e.swap e'.swap
  | .cap e e' => .cap e.swap e'.swap

@[simp] lemma Reading.depth_swap (e : Reading) : e.swap.depth = e.depth := by
  induction e <;> simp [*]

universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (W : PairSheet C) (D : Pole × Pole)

def rampFamily (g : Generator) (t : ℝ) : Subobject (W.obj D) :=
  if t ≤ 1 then W.lower D (t⁺ • g.drop) else ⊥

lemma rampFamily_anti (g : Generator) : Antitone (W.rampFamily D g) := by
  intro t s h
  by_cases hs : s ≤ 1
  · rw [rampFamily, rampFamily, _root_.ite_eq_left hs, _root_.ite_eq_left (h.trans hs)]
    exact W.lower_antitone D (smul_le_smul_of_nonneg_right (max_le_max h le_rfl) g.nonneg)
  · rw [rampFamily, _root_.ite_eq_right hs]; exact bot_le


section
variable [SubobjectComplete C]

lemma rampFamily_exhaustive (g) : ⨆ t, W.rampFamily D g t = ⊤ :=
  top_unique (le_iSup_of_le 0 (by simp [rampFamily]))

lemma rampFamily_separates (g) : ⨅ t, W.rampFamily D g t = ⊥ :=
  bot_unique (iInf_le_of_le 2 (by norm_num [rampFamily]))

/-- Elementary ramp. We form the left-regularization, which changes
nothing if the sheet has the pair lengths below this rectangle. -/
def ramp (g : Generator) : Score (Subobject (W.obj D)) :=
  Score.ofAnti _ (W.rampFamily_anti D g) (W.rampFamily_exhaustive D g)
    (W.rampFamily_separates D g)

lemma ramp_level_above (g : Generator) {t} (h : 1 < t) :
    (W.ramp D g).level t = ⊥ := by
  obtain ⟨s,hs,hst⟩ := exists_between h
  apply bot_unique
  change (⨅ b < t, W.rampFamily D g b) ≤ ⊥
  exact (iInf₂_le s hst).trans (by rw [rampFamily, _root_.ite_eq_right hs.not_ge])

lemma ramp_nonneg (g) : 0 ≤ W.ramp D g := by
  rw [Score.zero_eq, Score.const_le_iff]
  apply top_unique
  change ⊤ ≤ ⨅ b < 0, W.rampFamily D g b
  have h : ⊤ ≤ W.rampFamily D g 0 := by simp [rampFamily]
  exact le_iInf₂ fun _ hb => h.trans (W.rampFamily_anti D g hb.le)

lemma ramp_le (g) : W.ramp D g ≤ Score.const 1 := by
  intro a
  rw [Score.level_const]
  split
  · exact le_top
  · rw [W.ramp_level_above D g (not_le.mp ‹_›)]


lemma ramp_swap (g) : W.swap.ramp D g = W.ramp D.swap g.swap := by
  cases g <;> rfl

end

variable [Length C] [Length.Complete C]

lemma ramp_level_eq {r} (h : W.HasLengthsBelow r D)
    (g) (t : ℝ) : (W.ramp D g).level t = W.rampFamily D g t := by
  by_cases ht : t ≤ 1
  swap
  · rw [W.ramp_level_above D g (not_le.mp ht), rampFamily, _root_.ite_eq_right ht]
  have hm := W.rampFamily_anti D g
  have hle : W.rampFamily D g t ≤ (W.ramp D g).level t :=
    le_iInf₂ fun b hb => hm hb.le
  let f (s : ℝ) :=
    r * ((D.1.width - s⁺ * g.drop.1.width)⁺ * (D.2.width - s⁺ * g.drop.2.width)⁺)
  have hc : Continuous f := by
    unfold f
    simp only [posPart_def]
    fun_prop
  have he (s : ℝ) (hs : s ≤ 1) : size (W.rampFamily D g s) = f s := by
    have hn : 0 ≤ s⁺ • g.drop := ⟨smul_nonneg (posPart_nonneg _) g.nonneg.1,
      smul_nonneg (posPart_nonneg _) g.nonneg.2⟩
    rw [rampFamily, _root_.ite_eq_left hs, W.size_lower _ _ hn, h _ (sub_le_self _ hn)]
    simp [f]
  have hsize : size ((W.ramp D g).level t) ≤ f t := by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio t)))
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rw [← he s (hs.le.trans ht)]
    exact size_mono (iInf₂_le s hs)
  rw [← he t ht] at hsize
  by_contra ne
  exact (size_strictMono (lt_of_le_of_ne hle (Ne.symm ne))).not_ge hsize

lemma ramp_level {r} (h : W.HasLengthsBelow r D) (g)
    {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (W.ramp D g).level t = W.lower D (t • g.drop) := by
  rw [W.ramp_level_eq D h, rampFamily, _root_.ite_eq_left ht.2, posPart_eq_self.mpr ht.1]

def scoreRead (e : Reading) : Score (Subobject (W.obj D)) :=
  e.term.eval (W.ramp D)

@[simp] lemma scoreRead_atom (g) : W.scoreRead D (.atom g) = W.ramp D g := rfl

@[simp] lemma scoreRead_inf (e e') :
    W.scoreRead D (.inf e e') = W.scoreRead D e ⊓ W.scoreRead D e' := rfl

@[simp] lemma scoreRead_cap (e e') :
    W.scoreRead D (.cap e e') =
      (W.scoreRead D e + W.scoreRead D e') ⊓ Score.const 1 := rfl

lemma scoreRead_swap (e) :
    W.swap.scoreRead D e = W.scoreRead D.swap e.swap := by
  induction e with
  | atom g => exact W.ramp_swap D g
  | inf e e' ih ih' =>
    rw [scoreRead_inf, ih, ih']
    rfl
  | cap e e' ih ih' =>
    rw [scoreRead_cap, ih, ih']
    rfl

def reading (e : Reading) : ℝ := size ((W.scoreRead D e).level 1)


lemma reading_swap (e) :
    W.swap.reading D e = W.reading D.swap e.swap := by
  rw [reading, scoreRead_swap]
  rfl

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [Length C'] [Length.Complete C']

/-- Matching readings, with an overall scaling from the source to the
target. If the source has the rectangle length law, so does
the target at the indicated scale (by constant top readings). -/
def Matches (U : PairSheet C') (c : ℝ) : Prop :=
  ∀ D e, e.depth ≤ 2 → U.reading D e = c * W.reading D e

variable {W}

lemma Matches.swap {U : PairSheet C'} {c : ℝ} (h : W.Matches U c) :
    W.swap.Matches U.swap c := by
  intro D e he
  rw [reading_swap, reading_swap]
  exact h _ _ (by simpa)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet
