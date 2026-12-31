module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage.WeftSun
import OAI.Analysis.Langlands.Age.Profile

/-!
# Preparing the layer pulses
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage

open Analysis.Langlands

open EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {o : Bool} {Y : Sky T}
    {D : Deck} (s : Y.Stage o D) (N : ℕ → ℕ+)

variable {p : Y.Ports} {f : Age T.music.G}

private lemma continuously (hf : T.music.Tile f) (c : ℝ) :
    Continuous (c • f : Age T.music.G) :=
  hf.continuous.const_mul c

private lemma scaled (hf : T.music.Tile f) (h : Y.Ready) (iso : (s.lining N).Iso)
    {u : Brush T (T.reg · s.a)} {M c : ℝ} {j : Age T.music.G}
    {t r : T.music.Time → ℝ} {χ χ' : ℝ}
    (hc : 0 < c) (tn : 0 ≤ t) (tc : Continuous t) (e : ∀ z, j z = t z * (c * f z))
    (norm : ∀ z, r z = M * t z ^ 2)
    (deal : 0 ≤ j → ∀ l, (Y.A l).RelDeal o u M j χ')
    (pay : χ ≤ χ')
    {test : T.music.Time → D.X → D.X → ℝ → Prop}
    (say : ∀ w z, Y.Sees w z → 0 < f z →
      ∀ x y a, test z x y a → ∃ b, a = t z * b ∧
        (0 < j z → s.Says u w x y b (j z))) :
    (s.pane N hf).Hot (c • f) r χ test := by
  have pos z : 0 ≤ c * f z := mul_nonneg hc.le (hf.nonneg z)
  have jn : 0 ≤ j := fun z => show 0 ≤ j z from by rw [e]; exact mul_nonneg (tn _) (pos _)
  refine s.hot N (g := c • f) (r := r) hf h iso ⟨jn,pos,?_,?_,deal jn⟩ (continuously hf c)
    ((tc.mul (hf.continuous.const_mul c)).congr (fun z => (e z).symm))
    (fun _ => mul_pos hc) pay ?_
  · obtain ⟨L,hL⟩ := hf.compact.hasCompactSupport.bddAbove_image tc.continuousOn
    refine ⟨L,fun z => ?_⟩
    rw [e,Age.smul_apply]
    by_cases q : f z = 0
    · simp [q]
    exact mul_le_mul_of_nonneg_right (hL ⟨_,subset_tsupport _ q,rfl⟩) (pos _)
  · intro z; rw [norm,e,Age.smul_apply]; ring
  · intro w z hw hz x y a hx
    obtain ⟨b,rfl,q⟩ := say w z hw hz x y a hx
    exact ⟨b,(by rw [e,Age.smul_apply]; exact le_of_eq (by ring)),q⟩

private lemma short (j : Age T.music.G) (ξ : ℝ)
    (small : ∀ z, j z ≠ 0 → |z.1.toAdd - ξ| ≤ 1/25) :
    Surface.Short j :=
  ⟨ξ - 1/25,ξ + 1/25,by linarith,fun z hz => by
    by_contra q
    have b := abs_le.mp (small z q)
    exact hz ⟨by linarith,by linarith⟩⟩

private lemma heatPulse (stage : Y.Stage o p.D) (hf : T.music.Tile f)
    (hf' : T.music.Narrow f) (h : Y.Ready) (iso : (stage.lining N).Iso)
    (q : stage.Warm) {H : ℝ} (high : T.price * T.size stage.a ≤ H) :
    p.HotHeat (stage.pane N hf) H := by
  obtain ⟨u,b,say⟩ := q
  obtain ⟨ξ,l,a⟩ := hf'
  intro c t P hc ht bill
  have narrow : T.music.Narrow (t • c • f) := ⟨ξ,l,fun z hz =>
    a z (fun e => hz (by simp [e]))⟩
  refine stage.scaled N hf h iso (t := fun _ => t) (M := 1)
    hc (fun _ => ht) continuous_const (j := t • c • f) (fun _ => rfl)
    (fun _ => (one_mul _).symm) (fun jn i => (h.prices i).bare b jn narrow bill)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right high (sq_nonneg _)) _) ?_
  rintro w z hw hz _ _ _ ⟨x,P,rfl,rfl,rfl⟩
  exact ⟨2*t,by ring,say w z hw x P t ht _⟩

private lemma coolPulse (stage : Y.Stage o p.D) (hf : T.music.Tile f)
    (hf' : T.music.Narrow f) (h : Y.Ready) (iso : (stage.lining N).Iso)
    {β : Type} [Fintype β] {A : Matrix (FullIx (Entries n)) β ℂ} {M : ℝ}
    (q : stage.Cold A M) :
    p.HotCool (stage.pane N hf) A M := by
  obtain ⟨u,b,say⟩ := q
  obtain ⟨ξ,l,a⟩ := hf'
  intro c hc t tn tc j e
  have sj := short (T:=T) j ξ fun z hz =>
    (a z (fun h => hz (by rw [e,h]; simp))).1
  refine stage.scaled N hf h iso hc tn tc e (M:=M) (fun _ => rfl)
    (fun jn i => (h.prices i).cool o b jn sj) le_rfl ?_
  rintro w z hw hz _ _ _ ⟨x,P,rfl,rfl,rfl⟩
  exact ⟨2*M*t z,by ring,say w z hw x P _ (tn z) _⟩

lemma lit (stage : Y.Stage o p.D)
    (h : Y.Ready) (iso : (stage.lining N).Iso)
    (q : stage.Lit) {H : ℝ} (high : T.price * (mass n m + 4) ≤ H) :
    p.Lit (stage.lining N) H := fun _ hf a =>
  ⟨_,stage.heatPulse N hf a h iso q.warm
      ((mul_le_mul_of_nonneg_left q.small (h.arena 0).price_pos.le).trans high),
    stage.coolPulse N hf a h iso q.second,stage.coolPulse N hf a h iso q.aux,
    fun b => stage.coolPulse N hf a h iso (q.graph b),
    fun c hc _ _ _ => stage.sun N hf h (continuously hf c) (fun _ => mul_pos hc) _ _
      (fun w z e => q.sun w z e _ _ _)⟩

private lemma trainPulse {F : SR.Strip} (stage : Y.Stage o F.D) {r k δ : ℝ}
    (small : Real.exp (-δ*r) ≤ 1/25)
    (h : Y.Ready) (iso : (stage.lining N).Iso)
    (tr : F.Train p r) (q : stage.Race tr k δ) :
    tr.Lit (stage.lining N) k δ (T.d/2) := by
  intro ξ hξ hξ' f hf color band size
  let g := (2:ℝ) • f
  have paint : T.music.PureColor g := by
    obtain ⟨⟨l,a⟩,b⟩ := color
    simp only [Spectrum.PureColor,g,Age.smul_apply]
    exact ⟨⟨l,fun z h => by rw [a z h,mul_zero]⟩,
      fun x i j h => by rw [b x i j h]⟩
  have sg := short (T:=T) g (-ξ) fun z hz => by
    rw [sub_neg_eq_add]
    exact (band z (fun q => hz (by simp [g,q]))).trans small
  have paid z : Age.u z * g z ≤ T.d := by
    rw [show g z = 2 * f z from rfl,mul_left_comm]
    linarith [size z]
  have thin : Thin T true g := fun z =>
    (paid z).trans (by linarith [(h.arena 0).d_pos])
  obtain ⟨u,b,say⟩ := q ξ hξ hξ'
  refine ⟨_, stage.scaled N hf h iso (M:=F.M) (c:=2) (t:=fun _ => 1) (j:=g)
    (by norm_num) (fun _ => zero_le_one) continuous_const (fun _ => (one_mul _).symm)
    (fun _ => (by simp : F.M = F.M * 1^2))
    (fun jn i => (h.prices i).masked b ⟨sg,paint,jn⟩ thin) le_rfl ?_⟩
  rintro w z hw hz _ _ a ⟨i,j,t,t',hi,hj,ht,ht',hs,hs',rfl,rfl,rfl⟩
  exact ⟨_,(one_mul _).symm,fun p =>
    say w z hw (band z hz.ne') i j hi hj t t' ht ht' hs hs' _ p (paid z)⟩

theorem weave [HS.TraceAPI] (wet : T.Wet) (h : Y.Ready) (thread : Y.Thread) :
    Y.Woven Device.Ripe := by
  intro o p k δ H hδ hH col
  constructor
  · obtain ⟨s,q⟩ := col.ports
    obtain ⟨N,b⟩ := s.lining_uses h wet thread
    exact ⟨_,b,s.lit N h b.iso q hH⟩
  · obtain ⟨F,s,q⟩ := col.strip
    obtain ⟨N,b⟩ := s.lining_uses h wet thread
    refine ⟨F,_,_,b,half_pos (h.arena 0).d_pos,?_⟩
    have tiny : Tendsto (fun r => Real.exp (-δ*r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    filter_upwards [q,tiny.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/25))]
      with r qr small
    obtain ⟨tr,t⟩ := qr
    exact ⟨tr,s.trainPulse N small h b.iso tr t⟩

end OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Stage
