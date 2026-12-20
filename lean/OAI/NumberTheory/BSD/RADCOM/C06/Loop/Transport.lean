module

public import OAI.NumberTheory.BSD.RADCOM.Orthogonal
public import OAI.NumberTheory.BSD.RADCOM.C06.Loop.Path
public import OAI.NumberTheory.BSD.RADCOM.ST.QGroup

@[expose] public noncomputable section

open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Loop

open Color Moves

abbrev Gauge := ℍ ≃ₗᵢ[ℝ] ℍ

variable {α : Type*} [Moves α] {t : List α → ℝ} {S T U : Token α}

namespace Token

def Anchor (S : Token α) (x : α) : Prop :=
  x = S.i ∨ x = rv S.i ∨ x = S.b ∨ x = rv S.b ∨ x = S.x ∨ x = rv S.x

/-- Quaternion induction on anchor paths. -/
theorem Live.span (h : S.Live t) (b a : Color) (P : ℍ → Prop)
    (path : ∀ w, Walk b w a → (∀ x ∈ w, S.Anchor x) → P (S.eval t w))
    (add : ∀ {x y}, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) {x}, P x → P (c • x))
    (q : ℍ) : P q := by
  have m (w) (hw : Walk M w M) (ha : ∀ x ∈ w, S.Anchor x) : P (S.eval t w) := by
    have hp := path _ (((S.wh b).rev.append hw).append (S.wh a))
    rw [eval_append, eval_append, h.eval_rev, h.eval_hop, h.eval_hop, star_one, one_mul,
      mul_one] at hp
    apply hp
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx|hx)|hx
    · cases b <;> simp [hop] at hx; simp [hx, Anchor]
    · exact ha x hx
    · cases a <;> simp [hop] at hx; simp [hx, Anchor]
  have sub {x y} (hx : P x) (hy : P y) : P (x - y) := by
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using add hx (smul (-1) hy)
  have mj (w) (hw : Walk M w M) (ha : ∀ x ∈ w, S.Anchor x) :
      P (S.eval t w * qj) := by
    have mp := m _ (hw.append S.wb)
    have mn := m (w ++ S.conj) (hw.append (by simp [conj]))
    simp only [List.mem_append, or_imp, forall_and] at mp mn
    have g := sub (mp ⟨ha, by simp [Anchor]⟩) (mn ⟨ha, by simp [conj, Anchor]⟩)
    rw [eval_append, eval_append, eval_cons, eval_nil, mul_one,
      ← mul_sub, h.diff, mul_smul_comm] at g
    simpa only [inv_smul_smul₀ h.d_pos.ne'] using smul (S.d t)⁻¹ g
  rw [← qmk_eta q, qmk_eq]
  apply add
  · apply add
    · apply add
      · exact smul _ (m _ (.nil M) (by simp))
      · apply smul
        simpa [h.val_i] using m _ S.wi (by simp [Anchor])
    · apply smul
      simpa using mj _ (.nil M) (by simp)
  · apply smul
    simpa [h.val_i] using mj _ S.wi (by simp [Anchor])

/-- Test against anchors by inner products. -/
theorem Live.inner_ext (h : S.Live t) (b a : Color) {x y : ℍ}
    (ht : ∀ w, Walk b w a → (∀ z ∈ w, S.Anchor z) →
      ⟪x, S.eval t w⟫ = ⟪y, S.eval t w⟫) : x = y := by
  apply ext_inner_right ℝ
  refine h.span b a _ ht ?_ ?_
  · intros; rw [inner_add_right, inner_add_right]; congr 1
  · intros; rw [real_inner_smul_right, real_inner_smul_right]; congr 1

/-- Test against anchors by traces. -/
theorem Live.re_mul_ext (h : S.Live t) (b a : Color) {x y : ℍ}
    (ht : ∀ w, Walk b w a → (∀ z ∈ w, S.Anchor z) →
      (x * S.eval t w).re = (y * S.eval t w).re) : x = y := by
  apply star_injective
  apply h.inner_ext b a
  intro w hw ha
  simpa only [real_inner_quat_def', star_star] using ht w hw ha

theorem Live.val_eq (h : S.Live t) (x : α) (q : ℍ)
    (ht : ∀ w, Walk (src x) w (tgt x) → (∀ z ∈ w, S.Anchor z) →
      t (x :: w) / 2 = (q * S.eval t w).re) : S.val t x = q := by
  apply h.re_mul_ext (src x) (tgt x)
  intro w hw ha
  rw [← eval_cons, h.eval_re (show Walk (tgt x) (x :: w) (tgt x) by simp [hw]), ht w hw ha]

theorem Live.gauge_ext (h : S.Live t) {g g' : Gauge}
    (ht : ∀ w, Walk M w E → g (S.eval t w) = g' (S.eval t w)) : g = g' := by
  apply LinearIsometryEquiv.ext
  refine h.span M E _ (fun w hw _ => ht w hw) ?_ ?_
  · intros; rw [map_add, map_add]; congr 1
  · intros; rw [map_smul, map_smul]; congr 1

theorem gauge_exists (h : S.Live t) (k : T.Live t) :
    ∃ g : Gauge, ∀ w, Walk M w E → g (T.eval t w) = S.eval t w := by
  have : ∀ x, ∃ y : ℍ, ∀ w, Walk M w E → ⟪y, S.eval t w⟫ = ⟪x, T.eval t w⟫ := by
    apply k.span M E
    · intro u hu _
      exact ⟨S.eval t u, fun w hw => (h.eval_inner hu hw).trans (k.eval_inner hu hw).symm⟩
    · rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b, fun w hw => by rw [inner_add_left, inner_add_left, ha w hw, hb w hw]⟩
    · rintro c _ ⟨a,ha⟩
      exact ⟨c • a, fun w hw => by
        rw [real_inner_smul_left, real_inner_smul_left, ha w hw]⟩
  choose f spec using this
  let l : ℍ →ₗ[ℝ] ℍ := {
    toFun := f
    map_add' := by
      intro x y
      exact h.inner_ext M E fun w hw _ => by
        rw [spec _ w hw, inner_add_left, inner_add_left, spec x w hw, spec y w hw]
    map_smul' := by
      intro a x
      exact h.inner_ext M E fun w hw _ => by
        rw [spec _ w hw, real_inner_smul_left, real_inner_smul_left, spec x w hw]
        rfl }
  have path (w) (hw : Walk M w E) : f (T.eval t w) = S.eval t w :=
    h.inner_ext M E fun v hv _ => by
      rw [spec _ v hv, h.eval_inner hw hv, k.eval_inner hw hv]
  have iso (x : ℍ) : ∀ y, ⟪l x, l y⟫ = ⟪x,y⟫ := by
    apply k.span M E
    · intro w hw _
      change ⟪f x, f _⟫ = _
      rw [path w hw, spec _ w hw]
    · intro _ _ a b; rw [map_add, inner_add_right, inner_add_right, a, b]
    · intro _ _ a; rw [map_smul, real_inner_smul_right, real_inner_smul_right, a]
  let li : ℍ →ₗᵢ[ℝ] ℍ := ⟨l, fun x => by
    rw [norm_eq_sqrt_real_inner (l x), norm_eq_sqrt_real_inner x, iso]⟩
  exact ⟨li.toLinearIsometryEquiv rfl, path⟩

end Token

open Classical in
/-- Transport on paths E → M, from T-values to S-values. -/
def transport (t : List α → ℝ) (S T : Token α) : Gauge :=
  if h : S.Live t ∧ T.Live t then (Token.gauge_exists h.1 h.2).choose else 1

theorem transport_eval (h : S.Live t) (k : T.Live t) {w : List α} (hw : Walk M w E) :
    transport t S T (T.eval t w) = S.eval t w := by
  rw [transport, dite_eq_left ⟨h,k⟩]
  exact (Token.gauge_exists h k).choose_spec w hw

theorem transport_mul (h : S.Live t) (k : T.Live t) (l : U.Live t) :
    transport t S T * transport t T U = transport t S U := by
  apply l.gauge_ext
  intro w hw
  change transport t S T (transport t T U (U.eval t w)) = _
  rw [transport_eval k l hw, transport_eval h k hw, transport_eval h l hw]

theorem transport_self (h : S.Live t) : transport t S S = 1 :=
  h.gauge_ext fun _ hw => transport_eval h h hw

/-! ### Borel -/

theorem Token.continuousAt_d (S : Token α) : ContinuousAt S.d t := by
  exact ((continuous_const.sub (continuous_apply _)).sqrt).continuousAt

theorem Token.Live.continuousAt_coords (h : S.Live t) (w) :
    ContinuousAt (fun t => S.coords t w) t := by
  have e (u : List α) : ContinuousAt (fun t => t u) t := (continuous_apply _).continuousAt
  apply continuousAt_qmk
  · exact (continuous_apply _).continuousAt.div_const _
  · exact (continuous_apply _).neg.continuousAt.div_const _
  all_goals
    apply ContinuousAt.div_const
    exact ((e _).sub (e _)).neg.div
      S.continuousAt_d h.d_pos.ne'

theorem Token.Live.continuousAt_val (h : S.Live t) (x) :
    ContinuousAt (fun t => S.val t x) t := h.continuousAt_coords _

theorem Token.Live.continuousAt_eval (h : S.Live t) (w) :
    ContinuousAt (fun t => S.eval t w) t := by
  induction w with
  | nil => simp only [eval_nil]; exact continuousAt_const
  | cons x w ih =>
    simp only [eval_cons]
    exact (h.continuousAt_val x).mul ih

theorem continuousOn_transport :
    ContinuousOn (fun t => transport t S T) {t | S.Live t ∧ T.Live t} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Ortho.continuous_graph
  let L := {t | S.Live t ∧ T.Live t}
  have e (p : L × Gauge) :
      p.2 = transport p.1.val S T ↔
        ∀ w, Walk M w E → p.2 (T.eval p.1 w) = S.eval p.1 w :=
    ⟨fun a w hw => by rw [a, transport_eval p.1.property.1 p.1.property.2 hw],
      fun a => p.1.property.2.gauge_ext fun w hw =>
        (a w hw).trans (transport_eval p.1.property.1 p.1.property.2 hw).symm⟩
  change IsClosed {p : L × Gauge | p.2 = transport p.1.val S T}
  simp only [e, Set.ofPred_forall]
  apply isClosed_iInter
  intro w
  apply isClosed_iInter
  intro _
  apply isClosed_eq
  · apply continuous_snd.eval
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (x.1.property.2.continuousAt_eval w).comp (f := Subtype.val ∘ (@Prod.fst (↥L) Gauge))
      (continuous_subtype_val.comp continuous_fst).continuousAt
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact (x.1.property.1.continuousAt_eval w).comp (f := Subtype.val ∘ (@Prod.fst (↥L) Gauge))
      (continuous_subtype_val.comp continuous_fst).continuousAt

theorem isClosed_isTrace : IsClosed {t : List α → ℝ | IsTrace t} := by
  have e (t : List α → ℝ) : IsTrace t ↔
      t [] = 2 ∧
      (∀ a b u v, Walk b u a → Walk a v b → t (u ++ v) = t (v ++ u)) ∧
      (∀ a u v, Walk a u a → Walk a v a →
       t (u ++ v) + t (u ++ rev v) = t u * t v) :=
    ⟨fun h => ⟨h.nil, @h.cyc, @h.skein⟩, fun h => ⟨h.1,h.2.1 _ _ _ _,h.2.2 _ _ _⟩⟩
  simp only [e, Set.ofPred_and, Set.ofPred_forall]
  have f (u : List α) : Continuous (fun t : List α → ℝ => t u) := continuous_apply u
  apply IsClosed.inter (isClosed_eq (f _) continuous_const)
  apply IsClosed.inter
  · repeat' apply isClosed_iInter; intro
    exact isClosed_eq (f _) (f _)
  · repeat' apply isClosed_iInter; intro
    exact isClosed_eq ((f _).add (f _)) ((f _).mul (f _))

variable [Countable α]

theorem Token.measurable_live (S : Token α) : MeasurableSet {t | S.Live t} := by
  have e (t : List α → ℝ) : S.Live t ↔
      IsTrace t ∧ t [S.i] = 0 ∧ t [rv S.i,S.i] = 2 ∧
        t [rv S.b,S.b] = 2 ∧ t [rv S.x,S.x] = 2 ∧
        t [rv S.b,S.i,S.b,rv S.i] < 2 :=
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩, fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩
  simp only [e, Set.ofPred_and]
  apply MeasurableSet.inter isClosed_isTrace.measurableSet
  repeat' apply MeasurableSet.inter (isClosed_eq (continuous_apply _) continuous_const).measurableSet
  exact (isOpen_lt (continuous_apply _) continuous_const).measurableSet

theorem measurable_transport (S T : Token α) : Measurable (fun t => transport t S T) := by
  apply measurable_of_restrict_of_restrict_compl (S.measurable_live.inter T.measurable_live)
  · exact (continuousOn_iff_continuous_domRestrict.mp continuousOn_transport).measurable
  · have e : ({t | S.Live t} ∩ {t | T.Live t})ᶜ.domRestrict (fun t => transport t S T) =
        fun _ => 1 := by
      funext t
      exact dite_eq_right (show ¬(S.Live t ∧ T.Live t) from t.property)
    erw [e]
    exact measurable_const

end OAI.NumberTheory.BSD.RADCOM.Loop

namespace OAI.NumberTheory.BSD.RADCOM.Loop

/-! ### Restriction of trace data along move inclusions -/

open Color Moves

variable {α β : Type*} [Moves α] [Moves β]

structure Embeds (f : α → β) (t : List α → ℝ) (t' : List β → ℝ) : Prop where
  src_map (x) : src (f x) = src x
  tgt_map (x) : tgt (f x) = tgt x
  rv_map (x) : rv (f x) = f (rv x)
  trace_map : ∀ {a w}, Walk a w a → t' (w.map f) = t w

structure Anchors (f : α → β) (S : Token α) (S' : Token β) : Prop where
  i : S'.i = f S.i
  b : S'.b = f S.b
  x : S'.x = f S.x

namespace Embeds

variable {f : α → β} {t : List α → ℝ} {t' : List β → ℝ}
variable {a b : Color} {u : List α}
variable (h : Embeds f t t')
include h

theorem walk (hu : Walk b u a) : Walk b (u.map f) a := by
  induction u generalizing b with
  | nil => exact hu
  | cons x u ih =>
    rw [walk_cons] at hu
    rw [List.map_cons, walk_cons, h.tgt_map, h.src_map]
    exact ⟨hu.1, ih hu.2⟩

theorem rev_map : rev (u.map f) = (rev u).map f := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih, h.rv_map]

variable {S T : Token α} {S' T' : Token β} (s : Anchors f S S')
include s

theorem tau : S'.τ t' = S.τ t := by
  unfold Token.τ
  rw [s.i, s.b, h.rv_map, h.rv_map,
    ← h.trace_map (a := M) (by simp)]
  rfl

theorem live_iff (g : IsTrace t) (g' : IsTrace t') :
    S'.Live t' ↔ S.Live t := by
  have e₀ : t' [S'.i] = t [S.i] := by
    rw [s.i]; exact h.trace_map S.wi
  have ei : t' [rv S'.i, S'.i] = t [rv S.i,S.i] := by
    rw [s.i, h.rv_map, ← h.trace_map (a := M) (by simp)]
    rfl
  have eb : t' [rv S'.b, S'.b] = t [rv S.b,S.b] := by
    rw [s.b, h.rv_map, ← h.trace_map (a := M) (by simp)]
    rfl
  have ex : t' [rv S'.x, S'.x] = t [rv S.x,S.x] := by
    rw [s.x, h.rv_map, ← h.trace_map (a := E) (by simp)]
    rfl
  exact ⟨fun p => ⟨g, e₀.symm.trans p.i_re, ei.symm.trans p.i_back, eb.symm.trans p.b_back,
      ex.symm.trans p.x_back, (h.tau s).symm.trans_lt p.lt⟩,
    fun p => ⟨g', e₀.trans p.i_re, ei.trans p.i_back, eb.trans p.b_back,
      ex.trans p.x_back, (h.tau s).trans_lt p.lt⟩⟩

theorem coords (hu : Walk M u M) : S'.coords t' (u.map f) = S.coords t u := by
  unfold Token.coords
  have ex (x : α) (p : Walk M [x] M) :
      t' (u.map f ++ [f x]) = t (u ++ [x]) := by
    simpa using h.trace_map (hu.append p)
  have c : S'.conj = S.conj.map f := by simp [Token.conj, s.i, s.b, h.rv_map]
  rw [h.trace_map hu, c, s.i, s.b, ex _ S.wi, ex _ S.wb,
    ← List.map_append, ← List.map_cons, ← List.map_append]
  have e : [f S.i, f S.b] = [S.i,S.b].map f := rfl
  rw [e, ← List.map_append]
  unfold Token.d
  rw [h.tau s, h.trace_map (hu.append (by simp [Token.conj])),
    h.trace_map (hu.append (by simp)), h.trace_map (hu.append (by simp [Token.conj]))]

theorem val (x : α) : S'.val t' (f x) = S.val t x := by
  have hop (a) : S'.hop a = (S.hop a).map f := by cases a <;> simp [Token.hop, s.x]
  unfold Token.val
  rw [h.src_map, h.tgt_map, ← h.coords s (S.walk_route (Walk.one x))]
  simp [Token.route, hop, h.rev_map]

theorem eval : S'.eval t' (u.map f) = S.eval t u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih, h.val s]

theorem transport_eq (k : Anchors f T T') (g : IsTrace t) (g' : IsTrace t') :
    transport t' S' T' = transport t S T := by
  by_cases p : S.Live t ∧ T.Live t
  · apply p.2.gauge_ext
    intro w hw
    have p₁ := (h.live_iff s g g').mpr p.1
    have p₂ := (h.live_iff k g g').mpr p.2
    rw [transport_eval p.1 p.2 hw, ← h.eval k, transport_eval p₁ p₂ (h.walk hw), h.eval s]
  · have p' : ¬(S'.Live t' ∧ T'.Live t') := by
      rwa [h.live_iff s g g', h.live_iff k g g']
    simp only [transport, dite_eq_right p, dite_eq_right p']

end Embeds
end OAI.NumberTheory.BSD.RADCOM.Loop
