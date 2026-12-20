module

public import OAI.NumberTheory.BSD.C02.Compare.Amp

/-!
# Joint play

Join amplification witnesses on a product alphabet to obtain the
context on which the price comparison will be applied. In particular,
establish validity and the price formula correcting by background.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open scoped RankCircuits
open Filter Topology Mill Wisp
open scoped NumberField Classical

variable {B : Bench}

theorem same_sum {α : Type} {ι : Type*} (s : Finset ι) (x : ι → Table B α) (u w : α) :
    (∑ i ∈ s, x i).Same u w ↔ ∀ i ∈ s, (x i).Same u w := by
  simp [Config.Same, Multiset.mem_sum]
  aesop

variable {ι : Type} {A : ι → Slot}

namespace Header
variable (h : Header A) (g : Stage B)

def panel : Table B h.alphabet :=
  Config.record (g.peg 0) Prod.fst +
    (Config.record (g.peg (wall h.a)) Prod.fst +
      ∑ j, Config.record (g.peg (h.book.site (h.rack.kind j))) (fun r : h.alphabet => h.rack.decode r.2 j))

theorem final_panel : (h.panel g).Final := by simp [panel]

theorem sep_panel : (h.panel g).Sep := by
  rw [Config.sep_iff]
  intro u w t
  simp only [panel, Config.same_add, Config.same_record, same_sum, Finset.mem_univ, true_implies]
    at t
  exact Prod.ext t.1 (h.rack.decode.injective (funext t.2.2))

theorem charge_panel (σ) : Config.charge σ (h.panel g) = 0 := by
  simp [panel, map_sum]

theorem raise_shell (l : Gear) (v : B.V) :
    g.raise l v (fun _ => h.shell (B.K v)) =
      enc (B.emb v) (Config.scale (g.s l) (h.panel g)) := by
  simp only [shell, display, outs, pull_prod, pull_pull, Stage.raise_mul, Stage.raise_prod,
    Stage.raise_pull, Stage.raise_record, Bell.pull_record, Function.id_comp, Stage.loc_atScale,
    panel, map_add, map_sum, Config.scale_record, enc_add, enc_sum, enc_record]
  simp only [g.raise_record l v h.tag, Bell.pull_record, Stage.loc_atScale]
  rfl

end Header

variable [Fintype ι]

namespace SetList
variable (p : ι → SetList B)

@[implicit_reducible] def union : SetList B where
  Ix := Σ i, (p i).Ix
  stamp i := (p i.1).stamp i.2
  good i := (p i.1).good i.2

theorem fee_union : (union p).fee = ∑ i, (p i).fee := Fintype.sum_sigma _

theorem base_union (g k l v) : (union p).base g k l v = ∑ i, (p i).base g k l v :=
  Fintype.sum_sigma _

theorem ok_union {g k l} (h : (union p).Ok g k l) (i : ι) : (p i).Ok g k l :=
  fun j => h ⟨i,j⟩

end SetList

variable [Timbre]

structure Chorus (g : Stage B) (h : Header A) (p : ι → SetList B)
    (x : ∀ i, Song B (A i)) (δ : ℝ) where
  amp (i : ι) : Amp g (p i) (A i)
  works (i) : (amp i).Works (x i) δ

namespace Chorus
variable {g : Stage B} {h : Header A} {p : ι → SetList B} {x : ∀ i, Song B (A i)} {δ : ℝ}
variable (c : Chorus g h p x δ)

abbrev Alphabet := (∀ i, (c.amp i).X) × h.alphabet

def sendTo (i : ι) : c.Alphabet → (c.amp i).X × A i :=
  Prod.map (fun y => y i) (h.route i)

def cfg : Table B c.Alphabet :=
  Config.pull Prod.snd (h.panel g) +
  ∑ i, Config.pull (c.sendTo i) (c.amp i).cfg

def sym (i : (SetList.union p).Ix) (j : g.Occ ((SetList.union p).stamp i)) :
    c.Alphabet → 𝓞 ((SetList.union p).stamp i).t.F :=
  (c.amp i.1).sym i.2 j ∘ c.sendTo i.1

theorem final : c.cfg.Final := by
  simp [cfg, h.final_panel, (c.works _).final]

theorem sep (u w : c.Alphabet) (e : c.cfg.Same u w)
    (e' : ∀ i j, c.sym i j u = c.sym i j w) : u = w := by
  simp only [cfg, Config.same_add, Config.same_pull, same_sum,
    Finset.mem_univ, true_implies] at e
  have h₂ := h.sep_panel g e.1
  refine Prod.ext (funext fun i => ?_) h₂
  exact congrArg Prod.fst ((c.works i).sep _ _ (e.2 i) (fun a j => e' ⟨i,a⟩ j)
    (congrArg (h.route i) h₂))

def ctx (l₂ : Gear) : Angle.Context (SetList.union p).stamp B.grid g.n c.Alphabet where
  x := c.sym
  fits i j k := by
    obtain ⟨b,hb⟩ := (c.works i.1).fits i.2 j k
    exact ⟨b, fun y => hb (c.sendTo i.1 y)⟩
  cfg := Config.scale (g.s l₂) c.cfg
  final := (Config.final_scale (g.s_pos _)).mpr c.final
  valid := by
    constructor
    · rw [Config.sep_iff]
      simp only [Config.same_add, Config.same_scale, same_sum, Finset.mem_univ, true_implies,
        Config.same_record]
      exact fun u w e => c.sep u w e.1 e.2
    · exact (c.final.good.scale (g.s_pos _).le).add (by simp only [Config.good_sum, Config.good_record, implies_true])

theorem charge (l₂ : Gear) :
    (c.ctx l₂).charge ≤ B.fuel g.n / g.J *
      ((∑ i, (x i).bill g.J) - (1 + 1 / g.J) * (SetList.union p).fee + Fintype.card ι * δ) := by
  rw [Angle.Context.charge, div_le_iff₀ (by exact_mod_cast B.F.deg_pos)]
  have e : Fintype.card (RankCircuits.Arch B.F) = B.F.deg := NumberField.Embeddings.card ..
  rw [mul_comm _ (B.F.deg : ℝ)]
  rw [← e, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  change Config.charge σ (Config.scale _ c.cfg) ≤ _
  rw [Config.charge_scale, cfg, map_add, Config.charge_pull, h.charge_panel, zero_add, map_sum]
  simp only [Config.charge_pull]
  refine (Finset.sum_le_sum (fun i _ => (c.works i).charge σ)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    SetList.fee_union, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

def signal (k : ℝ) (l : Gear) (v : B.V) (t : ℕ+) : Signal (B.K v) c.Alphabet :=
  (h.shell (B.K v)).pull Prod.snd *
  ∏ i, ((c.amp i).signal k l v t).pull (c.sendTo i)

variable {k : ℝ} (hk : 0 < k) {l : Gear} (ok : (SetList.union p).Ok g k l)
variable (v : B.V)
include hk ok

theorem exposes (i : ι) :
    (c.amp i).Exposes (x i) k l v :=
  (c.works i).exposes k l hk (SetList.ok_union _ ok i) v

theorem trace (t : ℕ+) :
    (c.signal k l v t).trace =
      h.total (fun i => (x i).tone g.J k 1 l v ⟨g.n,t⟩) := by
  rw [signal, ← trace_close, close_pull_mul]
  unfold sendTo
  rw [close_pi (f := fun i (y : ∀ j, (c.amp j).X) => y i) Function.bijective_id
    (fun i => (c.amp i).signal k l v t) h.route]
  simp only [(c.exposes hk ok v _).close]
  rfl

variable [RunFacts]

omit hk ok in
theorem tokens :
    ∏ i, Bell.pull _ (c.sendTo i) ((c.amp i).tokens k l v) =
      ∏ i : (SetList.union p).Ix,
        ∏ j, g.token k l v ((SetList.union p).stamp i) j (c.sym i j) := by
  simp only [Amp.tokens, map_prod, Stage.pull_token]
  symm
  exact Fintype.prod_sigma _

variable [Chime.API] (l₂ : Gear) {r : ℝ} (hr : 0 < r) (he : r * g.s l₂ = g.s l)
include hr he

theorem bell :
    (c.ctx l₂).bell g.R g.J g.L l k r v = g.raise l v (c.signal k l v) := by
  change enc (B.emb v) (Config.scale r (Config.scale (g.s l₂) c.cfg)) *
    (∏ i, ∏ j, g.token k l v ((SetList.union p).stamp i) j (c.sym i j)) = _
  rw [Config.scale_scale hr.le (g.s_pos l₂).le, he, cfg]
  unfold signal
  simp only [Stage.raise_mul, Stage.raise_prod, Stage.raise_pull, h.raise_shell,
    (c.exposes hk ok v _).raise, map_add, map_sum, ← Config.pull_scale, enc_add, enc_sum,
    enc_pull, map_mul]
  simp only [Finset.prod_mul_distrib, tokens, mul_assoc]

def bg (t : ℕ+) := ∑ i, (c.amp i).bg t

variable [Angle.Comparison] (S : Stock B) (m : S.pf.Stake v)

theorem priced :
    Tendsto (fun t => g.s l *
      (observe (S.pf.market v m) (h.hear x S g.J k 1 l v) g.n t + c.bg t))
      divF (𝓝 ((c.ctx l₂).price S.pf g.R g.J g.L l k r v m)) := by
  let M := S.pf.market v m
  change Tendsto _ _ (𝓝 (M.cost _ - (SetList.union p).base g k l v))
  have hs := Angle.Comparison.safe (c.ctx l₂) g.R g.J g.L l k hr v
  rw [c.bell hk ok v l₂ hr he] at hs ⊢
  rw [SetList.base_union]
  refine ((g.heard l v S M _ hs).sub (tendsto_finsetSum _ fun i _ =>
    (c.exposes hk ok v i).rent S M)).congr fun t => ?_
  simp only [c.trace hk ok v, observe, Header.hear, Header.prize, RankCircuits.Mean.sub,
    RankCircuits.Mean.sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← mul_sub,
    sub_sub_eq_add_sub, bg]
  rw [add_sub_right_comm]

omit hk ok hr he [Timbre] [RunFacts] [Chime.API] [Angle.Comparison] in
lemma adjust {s : ℝ} (hs : 0 < s) {a b : ℕ+ → ℝ} {z : ℝ}
    (ha : RankCircuits.Mean.Bounded a)
    (hz : Tendsto (fun t => s * (a t + b t)) divF (𝓝 z)) :
    z = s * (limUnder divF a + limUnder divF b) := by
  have h := RankCircuits.Mean.tendsto_ofUltra_avg divUF ha
  have t := (hz.div_const s).sub h
  simp only [mul_div_cancel_left₀ _ hs.ne', add_sub_cancel_left] at t
  rw [t.limUnder_eq, h.limUnder_eq, add_sub_cancel, mul_div_cancel₀ _ hs.ne']

theorem price :
    (c.ctx l₂).price S.pf g.R g.J g.L l k r v m =
      g.s l * (reading (S.pf.market v m) (h.hear x S g.J k 1 l v) g.n + limUnder divF c.bg) := by
  refine adjust (g.s_pos l) ?_ (c.priced hk ok v l₂ hr he S m)
  exact ⟨_, fun t => ((S.pf.market v m).mean t).abs_avg_le_of_forall
    (fun _ => h.hear_bound x S g.pos hk one_pos l v _)⟩

end Chorus

open Angle (kappa kappa_pos)
open RankCircuits (Mean)

omit [Timbre] in
lemma placeMean_ext (f : B.F.Pl → ℝ) :
    ∑ w ∈ B.S, B.F.wt w * f w = B.W * B.placeMean.avg (fun w => f w) := by
  simp only [Bench.placeMean, mul_div_cancel₀ _ B.W_pos.ne', Bench.wt]
  exact (Finset.sum_attach B.S (fun w => B.F.wt w * f w)).symm

def ratio (l₁ l₂ : Gear) : ℝ := (l₂ : ℝ) / l₁
omit [Timbre] in
lemma ratio_pos (l₁ l₂ : Gear) : 0 < ratio l₁ l₂ := div_pos l₂.prop l₁.prop

def margin (B : Bench) (ι : Type) [Fintype ι] (J : ℝ) (l : Gear) (ε : ℝ) :=
  ε * B.W * J / l / ((Fintype.card ι : ℝ) + 1)

omit [Timbre] in
lemma margin_budget (J : ℝ) (hJ : 0 < J) (fuel fee ε : ℝ) (l : Gear) (f : ι → ℝ) :
    let δ := margin B ι J l ε
    fuel / J * ((∑ i, f i) - fee + Fintype.card ι * δ) + fuel / J * (fee + δ) =
      B.W * (fuel / l) * ((∑ i, (l:ℝ) * f i / B.W / J) + ε) := by
  simp only [margin, ← Finset.sum_div, ← Finset.mul_sum]
  have := B.W_pos
  have : (0 : ℝ) < l := l.prop
  field_simp
  ring

variable [RunFacts] [Chime.API] [Angle.Comparison]

theorem Chorus.level {g : Stage B} {h : Header A} {p : ι → SetList B}
    {x : ∀ i, Song B (A i)}
    (S : Stock B) (l₁ l₂ : Gear)
    (ok₁ : (SetList.union p).Ok g 1 l₁)
    (ok₂ : (SetList.union p).Ok g (kappa g.J) l₂)
    (v : B.V) (m : S.pf.Stake v) (ε : ℝ)
    (c : Chorus g h p x (margin B ι g.J l₂ ε))
    (cmp : let y := (c.ctx l₂).price S.pf g.R g.J g.L
           let r := ratio l₁ l₂
           ∑ w ∈ B.S, B.F.wt w *
             (y l₁ 1 r v m / r - y l₂ (kappa g.J) 1 w (S.pf.whole w)) ≤
             (c.ctx l₂).charge + B.fuel g.n / g.J *
               ((1 + 1 / g.J) * (SetList.union p).fee + margin B ι g.J l₂ ε)) :
    reading (S.pf.market v m) (h.hear x S g.J 1 1 l₁ v) g.n ≤
      B.placeMean.avg (fun w => reading (S.bazaar w) (h.hear x S g.J (kappa g.J) 1 l₂ w) g.n)
        + (∑ i, (x i).due g.J l₂) + ε := by
  have hr := ratio_pos l₁ l₂
  have scale : ratio l₁ l₂ * g.s l₂ = g.s l₁ := by
    have : (0 : ℝ) < l₁ := l₁.prop
    have : (0 : ℝ) < l₂ := l₂.prop
    unfold ratio Stage.s
    field_simp
  dsimp only at cmp
  rw [placeMean_ext] at cmp
  simp only [c.price one_pos ok₁ v l₂ hr scale S m,
    c.price (kappa_pos g.pos) ok₂ _ l₂ one_pos (one_mul _) S,
    ← scale, mul_assoc (ratio l₁ l₂), mul_div_cancel_left₀ _ hr.ne',
    ← mul_sub, add_sub_add_right_eq_sub, Mean.const_mul, Mean.sub, Mean.const] at cmp
  rw [← mul_assoc] at cmp
  rw [add_assoc, ← sub_le_iff_le_add']
  exact (mul_le_mul_iff_right₀ (mul_pos B.W_pos (g.s_pos l₂))).mp
    (cmp.trans ((add_le_add (c.charge l₂) le_rfl).trans_eq
      (margin_budget g.J g.pos _ _ ε l₂ (fun i => (x i).bill g.J))))

def choir (S : Stock B) (comp : Angle.Compares B.C B.grid) : Choir S where
  sings := Song.Dynamic
  compare {J} hJ l₁ l₂ m {ι} _ {A} h x hx := by
    refine Header.compare_of_level S hJ l₁ l₂ m.1 m.2 h x ?_
    intro ε hε
    have pos : 0 < J := by linarith
    have hp : 0 < margin B ι J l₂ ε :=
      div_pos (div_pos (mul_pos (mul_pos hε B.W_pos) pos) l₂.prop) (by positivity)
    choose p hw using hx
    let u := SetList.union p
    filter_upwards [comp S.pf B.S B.nonempty u.stamp u.good J hJ (J^5) (pow_pos pos _) l₂ l₂.prop
      _ hp, u.eventually_ok pos 1 l₁, u.eventually_ok pos (kappa J) l₂,
      eventually_all.mpr (fun i => hw i J pos _ hp)] with n hcmp ok₁ ok₂ hw
    obtain ⟨R,hR⟩ := hcmp
    choose a ha using fun i => hw i R
    let c : Chorus ⟨J, pos, n, R⟩ h p x (margin B ι J l₂ ε) := ⟨a, ha⟩
    exact fun j hj => c.level S l₁ l₂ (ok₁ R) (ok₂ R) m.1 j ε
      (hR (c.ctx l₂) l₁ l₁.prop _ m.1.prop _ hj)

end OAI.NumberTheory.BSD.C02.Rehearsal
