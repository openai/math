module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceConst
import OAI.NumberTheory.Langlands.RawPP.Height.HeightBasic
public import OAI.NumberTheory.Langlands.BlochKato.Actuator
import OAI.NumberTheory.Langlands.MatVec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality

/-! # Length and locality of actuator gates -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.Actuator

open Mark ArithmeticIntersections.Packet

variable {S : Space} (A : Actuator S) {a b : Mat}

private theorem mono {x y : S.pred a} (h : x ≤ y) : S.len x ≤ S.len y :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun l => (S.strict l).le)

private theorem eq_of_len {x y : S.pred a} (h : x ≤ y) (l : S.len x = S.len y) : x = y :=
  h.eq_or_lt.resolve_right (fun lt => (S.strict lt).ne l)

private theorem map_le (f : Mor a b) (x) : S.len (S.map f x) ≤ S.len x := by
  rw [S.len.add f x]
  exact le_add_of_nonneg_left (S.len.bot.symm.le.trans (mono bot_le))

private theorem len_map (f : Mor a b) (x) (h : x ⊓ S.pre f ⊥ ≤ ⊥) :
    S.len x = S.len (S.map f x) := by rw [S.len.add f x, le_bot_iff.mp h]; simp

variable {c : Circuit}

private theorem mulZero {v} (h : S.model.mem (A.graph c a) (S.model.pair 0 v)) : v = 0 := by
  have : S.model.mem (A.act c ⊥) v := (S.model.mem_image ..).mpr ⟨0,S.model.zero_mem _,h⟩
  simpa using this

private theorem unique {u v w}
    (h : S.model.mem (A.graph c a) (S.model.pair u v))
    (h' : S.model.mem (A.graph c a) (S.model.pair u w)) : v = w := by
  have := S.model.sub_mem h h'
  rw [S.model.pair_sub_pair, sub_self] at this
  exact sub_eq_zero.mp (A.mulZero this)

private theorem fst {x} (h : x ≤ A.graph c a) : S.len x = S.len (S.map bip.fst x) := by
  apply len_map
  rw [S.le_iff]
  intro v
  induction v using S.model.bip_induction
  simp only [S.model.mem_inf, S.model.mem_pre, S.model.fst_pair, S.model.mem_bot]
  rintro ⟨hx,rfl⟩
  rw [A.mulZero (S.model.mono h hx), S.model.pair_zero]

private theorem len_act_le (c) (x : S.pred a) : S.len (A.act c x) ≤ S.len x := by
  refine (map_le bip.snd _).trans ?_
  rw [A.fst inf_le_left]
  exact mono (S.map_le_iff.mpr inf_le_right)

@[simp] theorem len_act (c) (x : S.pred a) : S.len (A.act c x) = S.len x :=
  le_antisymm (A.len_act_le c x) (by simpa using A.len_act_le c⁻¹ (A.act c x))

theorem len_graph (c) (a) : S.len (A.graph c a) = S.len (⊤ : S.pred a) := by
  apply le_antisymm
  · rw [A.fst le_rfl]; exact mono le_top
  · rw [← A.len_act c ⊤]
    exact (map_le bip.snd _).trans (mono inf_le_left)

private theorem natural (f : Mor a b) {u v}
    (h : S.model.mem (A.graph c a) (S.model.pair u v)) :
    S.model.mem (A.graph c b) (S.model.pair (S.model.act f u) (S.model.act f v)) := by
  have h' : S.model.mem (S.seq (A.graph c a) (S.graph f)) (S.model.pair u (S.model.act f v)) :=
    (S.model.pair_mem_seq ..).mpr ⟨v,h,by simp⟩
  rw [A.nat, S.model.pair_mem_seq] at h'
  simpa using h'

open Mat

local notation "U" => Mat.one
local notation "L" => left (default : Idx U) (b := U)
local notation "R" => right (default : Idx U) (a := U)

private theorem row_pair (x : S.pred a) {v} (hv : S.model.mem (S.rect x (A.graph c U)) v) (i) :
    S.model.mem (A.graph c U) (S.model.pair (S.model.matVec (S.model.act (col L) v) i) (S.model.matVec (S.model.act (col R) v) i)) := by
  have h : S.model.mem (S.pre (row i) (A.graph c U)) v :=
    S.model.mono (le_trans inf_le_right (Finset.inf_le (Finset.mem_univ i))) hv
  rw [S.model.mem_pre] at h
  rw [S.model.matVec_col, S.model.matVec_col, ← S.model.matVec_row, ← S.model.matVec_row,
    ← S.model.matVec_fst, ← S.model.matVec_snd, S.model.matVec_one, S.model.matVec_one, S.model.pair_eta]
  exact h

private theorem map_col (x : S.pred a) (y : S.pred b) (j) :
    S.map (col j) (S.rect x y) ≤ x :=
  S.map_le_iff.mpr (le_trans inf_le_left (Finset.inf_le (Finset.mem_univ j)))

private theorem map_col_left (x : S.pred a) (h : Apart x (A.graph c U)) :
    S.map (col L) (S.rect x (A.graph c U)) = x := by
  apply eq_of_len (map_col ..)
  rw [← len_map, S.len_rect _ _ h, len_graph, S.len_one, mul_one]
  rw [S.le_iff]
  intro v hv
  rw [S.model.mem_inf, S.model.mem_pre, S.model.mem_bot] at hv
  rw [S.model.mem_bot]
  apply S.model.matVec.injective
  rw [map_zero]
  funext ij; induction ij using prodCases with | mk i j =>
  rw [← S.model.matVec_col]
  cases j using bipCases
  · rename_i j
    rw [Subsingleton.elim j default, hv.2, map_zero]
    rfl
  · rename_i j
    rw [Subsingleton.elim j default]
    have := A.row_pair x hv.1 i
    rw [hv.2, map_zero, Pi.zero_apply] at this
    exact A.mulZero this

/-- Disjoint support from the graph implies invariance under the action. -/
theorem act_of_apart (x : S.pred a) (h : Apart x (A.graph c Mat.one)) : A.act c x = x := by
  refine eq_of_len ?_ (A.len_act ..)
  rw [S.le_iff]
  intro u hu
  obtain ⟨w,hw,hwu⟩ := (S.model.mem_image ..).mp hu
  rw [← A.map_col_left x h, S.model.mem_map] at hw
  obtain ⟨v,hv,rfl⟩ := hw
  have e : u = S.model.act (col R) v := by
    apply S.model.matVec.injective
    funext i
    exact A.unique (A.natural (pr i) hwu) (A.row_pair x hv i)
  exact e.symm ▸ S.model.mono (map_col _ _ R) (S.model.map_mem _ hv)

theorem supports_graph {s} (h : Moves s c) (a) : Supports s (A.graph c a) := by
  intro g hg
  apply A.conj
  have eq (x : Config) : Agree s (g • x) x := by
    intro w hw
    have he : g⁻¹ • w = w := inv_smul_eq_iff.mpr (hg w hw).symm
    let f : Copy → Alpha w.tag := fun t => x ⟨w.tag,t⟩
    exact congrArg f (congrArg Wire.copy he)
  intro x
  apply Agree.eq ((eq (c x)).trans (h.within (eq x).symm))
  apply Agree.trans _ (h.off (g • x)).symm
  intro w hw
  have hw' : g⁻¹ • w ∈ sᶜ := by
    intro hi
    have e := hg _ hi
    rw [smul_inv_smul] at e
    exact hw (e.symm ▸ hi)
  exact h.off x (g⁻¹ • w) hw'

private theorem moves_inter {s t} (h : Moves s c) (h' : Moves t c) : Moves (s ∩ t) c where
  off x w hw := by
    by_cases hs : w ∈ s
    · exact h'.off x w (fun ht => hw ⟨hs,ht⟩)
    · exact h.off x w hs
  within {x y} e w hw := by
    obtain ⟨z,hx,hy⟩ := exists_agree s x y
    refine (h.within hx.symm w hw.1).trans (h'.within ?_ w hw.2)
    intro i hi
    by_cases hs : i ∈ s
    · exact (hx i hs).trans (e i ⟨hs,hi⟩)
    · exact hy i hs

theorem local_act {s} (hs : Local s) {x : S.pred a} (hx : Supports s x)
    (c : Circuit) (hc : Moves sᶜ c) : A.act c x = x := by
  obtain ⟨t,ht,h⟩ := c.exists_moves
  exact A.act_of_apart x
    ⟨s,t ∩ sᶜ,hs, Local.of_finite (ht.inter_of_left _), hx,
      A.supports_graph (moves_inter h hc) _,Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha)⟩


variable {g : S.Gauge}

theorem gauge_act (h : A.Flat g) (c) (x : S.pred a) : g (A.act c x) = g x := by
  have hp d (y : S.pred a) : g (A.act d y) ≤ g y :=
    (g.image_le _ _).trans (by rw [h, zero_add])
  exact le_antisymm (hp c _) (by simpa using hp c⁻¹ (A.act c x))

/-- Restrict actuator to the zero-height space. -/
noncomputable def const (g : S.Gauge) (h : A.Flat g) :
    Actuator (S.const {g}).space :=
  A.pull (S.const {g}).emb fun d i => by
    refine ⟨⟨A.graph d i, ?_⟩, rfl⟩
    rw [Space.const_mem]; rintro _ rfl; exact h _ _

@[simp] theorem map_const (h : A.Flat g) : (A.const g h).map (S.const {g}).emb = A :=
  A.map_pull ..

theorem exact_const (h : A.Flat g) (he : A.Exact) : (A.const g h).Exact :=
  exact_of_map _ _ (by rwa [map_const])

@[simp] theorem emb_act_const (h : A.Flat g) (c) (x : (S.const {g}).space.pred a) :
    (S.const {g}).emb ((A.const g h).act c x) = A.act c ((S.const {g}).emb x) := by
  rw [← act_map, map_const]

end OAI.NumberTheory.Langlands.BlochKato.Actuator
