module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Phase.PhaseSpan

/-!
# Bounds on two-slot flaws
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open bip

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}] {k : Sky s G H}
    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K}
    {O : Orchestra σ G H} {p : s.Score O.motif} {d : ℝ} {ζ : Tie G H}

namespace Phase
variable (r : Phase k g d t p ζ) {a b : ℝ}
local notation "A" => t + 2*d

/-- Small-slot paper (the shadow in the big slot is no longer needed). -/
structure Page (r : Phase k g d t p ζ)
    (f : s.Ray X Y) (v : s.SunRay r.small X Y) (z : P.pred (bip X Y)) : Prop where
  bare (b : ℝ) : Stage.bare k g b z = (s.road b).graphSb (s.D.W.coeff f b)
  small : r.D.x.projected d z = (s.reel t r.small).graphSb (s.D.W.coeff v t)

omit [Serre.Available] [Brew] [Wires.ExtensionKit] in
private theorem fst_unique
    {K' C : Ac.{0}} [Abel C] {X' Y' : K'}
    {F : AF K' C} {u : Mor (F X') (F Y')}
    {x y} (hx : x ∈ F.graphSb u) (hy : y ∈ F.graphSb u)
    (h : F.map fst x = F.map fst y) : x = y := by
  rw [F.mem_graphSb] at hx hy
  rw [← F.pair_eta x, ← hx, h, hy,F.pair_eta]

namespace Page

variable {r} {f : s.Ray X Y} {v : s.SunRay r.small X Y} {z : P.pred (bip X Y)}
    (c : Page r f v z)
include c

private theorem unique {x y} (hx : x ∈ r.D.y.film A z) (hy : y ∈ r.D.y.film A z)
    (h : (s.reel t r.pool).map fst x = (s.reel t r.pool).map fst y) : x = y := by
  obtain ⟨u,hu⟩ := r.ok.y_graph r.posA le_rfl (c.bare _)
  have ha := (show A ∈ Set.Icc 0 A from ⟨r.posA.le,le_rfl⟩)
  rw [← r.ok.y.placed ha, hu] at hx hy
  rcases hx with ⟨x,hx,rfl⟩
  rcases hy with ⟨y,hy,rfl⟩
  rw [← Mor.seq_apply, ← Mor.seq_apply, ← actSlot_nat, Mor.seq_apply,Mor.seq_apply] at h
  have hxy := fst_unique (F := s.reel t (r.D.rail.T A)) hx hy (r.ok.y.monic ha X h)
  rw [hxy]

private theorem cover (hb : 0 < b) (hb' : b ≤ A)
    {x} (hx : x ∈ r.D.y.endpt b X) :
    ∃ y ∈ r.D.y.film b z, (s.reel t r.pool).map fst y = x := by
  obtain ⟨u,hu⟩ := r.ok.y_graph hb hb' (c.bare _)
  rw [← r.ok.y.endpt ⟨hb.le,hb'⟩] at hx
  rcases hx with ⟨x,rfl⟩
  rw [← r.ok.y.placed ⟨hb.le,hb'⟩,hu]
  refine ⟨_,⟨(s.reel t _).pair x (u x),(AF.pair_mem_graphSb ..).mpr rfl,rfl⟩,?_⟩
  rw [← Mor.seq_apply, ← actSlot_nat,Mor.seq_apply, AF.fst_pair]

private theorem contact (hb : 0 < b) (hb' : b ≤ A) {x} (hx : x ∈ r.shade b X) :
    ∃ w ∈ r.D.y.film b z,
      (s.reel t r.pool).map fst w = r.slipIn X x ∧
      (s.reel t r.pool).map snd w = r.slipIn Y (s.D.W.coeff v t x) := by
  rw [r.shade_eq ⟨hb.le,hb'⟩,Mor.mem_pull] at hx
  obtain ⟨w,hw,ew⟩ := c.cover hb hb' hx
  refine ⟨w,hw,ew,?_⟩
  let y := (s.reel t r.small).pair x (s.D.W.coeff v t x)
  have e : w = s.actSlot t _ (r.D.x.place d) y := by
    apply c.unique (r.ok.y.mono hb.le hb' le_rfl z hw)
    · apply r.ok.crossing z
      rw [← r.ok.x.placed r.atSmall,c.small]
      exact ⟨_,(AF.pair_mem_graphSb ..).mpr rfl,rfl⟩
    · rw [ew, ← Mor.seq_apply, ← actSlot_nat,Mor.seq_apply]
      unfold y; rw [AF.fst_pair]; rfl
  rw [e, ← Mor.seq_apply, ← actSlot_nat,Mor.seq_apply]
  unfold y; rw [AF.snd_pair]; rfl

theorem filtered (n) : (r.span n).Filtered t v := by
  rintro (_|j) _
  · rw [r.span_onLeft,r.dial_zero,r.shade_bot,Mor.push_bot]
    exact bot_le
  rw [r.span_onLeft,r.span_onLeft,r.shade_eq (r.dial_mem n _) Y]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨w,hw,-,ew⟩ := c.contact (r.dial_pos n j) (r.dial_mem n _).2 hx
  rw [Mor.mem_pull, ← ew, ← r.ok.y.endpt (r.dial_mem n _)]
  have hw' := r.ok.y.within (r.dial_mem n _) z hw
  rw [← r.ok.y.endpt (r.dial_mem n _)] at hw'
  obtain ⟨w,rfl⟩ := hw'
  rw [← Mor.seq_apply, ← actSlot_nat,Mor.seq_apply]
  exact ⟨_,rfl⟩

omit c in
private def remainder (q : r.Step a b) (f : s.Ray X Y) :
    Mor (s.slip t r.pool (bip X Y)) (s.slip t q.V Y) :=
  s.actSlot t _ q.P ≫ₐ
    ((s.reel t q.V).map snd -
      (s.reel t q.V).map fst ≫ₐ s.D.W.coeff (s.D.R.active.wr f q.V) t)

private theorem kills (q : r.Step a b) :
    s.D.R.cyl r.pool (Stage.bare k g t z) ⊔ r.D.y.endpt a (bip X Y)
      ≤ (remainder q f).ker := by
  unfold remainder
  rw [Mor.ker_seq,c.bare,cyl_root]
  apply sup_le
  · rw [← Mor.push_le_iff]
    refine le_trans (b := (s.reel t q.V).graphSb
      (s.D.W.coeff (s.D.R.active.wr f q.V) t)) ?_ ?_
    · apply ((transport t q.P).graphSb_inc ..).mpr
      symm
      have h := (s.D.R.stored.supports_top f).commute q.quiet disjoint_bot_right
      unfold Active.Commute at h
      have e := congrArg (fun x => s.D.W.coeff x t) h
      rw [Wires.coeff_seq,Wires.coeff_seq] at e
      exact e
    · intro x hx
      rw [Mor.mem_ker,Mor.sub_apply,Mor.seq_apply,sub_eq_zero]
      exact ((AF.mem_graphSb ..).mp hx).symm
  · rw [← q.grade]
    intro x hx
    rw [Mor.mem_pull, (Mor.mem_ker ..).mp hx.2]
    exact Sb.zero_mem _

omit c in
private def error (q : r.Step a b) (f : s.Ray X Y) (v : s.SunRay r.small X Y) :=
  s.D.W.coeff ((v ≫ₐ s.D.R.active.wl (s.root Y) q.port) -
    (s.D.R.active.wl (s.root X) q.port ≫ₐ s.D.R.active.wr f q.V)) t

private theorem reads (hb : 0 < b) (hb' : b ≤ A) (q : r.Step a b) :
    (error q f v).push (r.shade b X) ≤ (remainder q f).push (r.D.y.film b z) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨w,hw,ew₁,ew₂⟩ := c.contact hb hb' hx
  refine ⟨w,hw,?_⟩
  rw [error,Wires.coeff_sub,Wires.coeff_seq,Wires.coeff_seq,
      remainder,Mor.seq_sub, ← Mor.seq_assoc, ← actSlot_nat, ← actSlot_nat]
  rw [Step.port,Active.wl_seq,Active.wl_seq,Wires.coeff_seq,Wires.coeff_seq]
  simp only [Mor.sub_apply,Mor.seq_apply,ew₁,ew₂]
  rfl

theorem budget {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ n, r.tick n ≤ δ →
      ∀ j, j < (r.span n).n → (r.span n).flaw t f v j ≤ ε * r.tick n := by
  obtain ⟨δ,hd,h⟩ := r.ok.thin z hε
  refine ⟨δ,hd,fun n hn j hj => ?_⟩
  let q := r.step n j
  change (len s.D.C).sb ((error q f v).push (r.shade (r.dial n (j+1)) X)) ≤ _
  rw [← r.dial_sub n j hj]
  have hδ : r.dial n (j+1) - r.dial n j ≤ δ := by rwa [r.dial_sub n j hj]
  apply le_trans _ (h (r.dial_mem n j).1 (r.dial_mono _ (Nat.le_succ _))
    (r.dial_mem _ _).2 hδ)
  apply le_trans ((len s.D.C).sb_mono (c.reads (r.dial_pos n j) (r.dial_mem _ _).2 q))
  rw [le_sub_iff_add_le]
  exact le_trans
    (add_le_add_right
      ((len s.D.C).sb_mono (inf_le_inf le_rfl (c.kills q))) _)
    ((len s.D.C).sb_push_add _ _).le

theorem limit : Tendsto (fun n => ∑ j ∈ Finset.range (r.span n).n,
    (r.span n).flaw t f v j) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro ε hε
    exact Eventually.of_forall fun n =>
      hε.trans_le (Finset.sum_nonneg fun j _ => (len s.D.C).sb_nonneg _)
  · intro ε hε
    obtain ⟨η,hη,hη'⟩ := exists_between hε
    obtain ⟨δ,hδ,h⟩ := c.budget (div_pos hη r.posA)
    filter_upwards [r.tick_zero.eventually (gt_mem_nhds hδ)] with n hn
    suffices ∑ _j ∈ Finset.range (r.span n).n, (η/(A)) * r.tick n = η from
      lt_of_le_of_lt (Finset.sum_le_sum fun j hj => h n hn.le j (Finset.mem_range.mp hj))
        (lt_of_eq_of_lt this hη')
    rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul,tick,show (r.span n).n = n+1 from rfl]
    push_cast
    field_simp [r.posA.ne', show (n:ℝ)+1 ≠ 0 by positivity]

end Page

theorem dawn [H.Sound] : r.day.Dawn d k.floor p := by
  refine r.dawn_of_spans ⟨r.span,r.span_fair,?_⟩
  intro X Y f u v h
  obtain ⟨z,hz,hv⟩ := Sun.paper_small h
  have c : Page r f v z := ⟨hz,hv⟩
  exact ⟨c.filtered,c.limit⟩

end Phase
end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
