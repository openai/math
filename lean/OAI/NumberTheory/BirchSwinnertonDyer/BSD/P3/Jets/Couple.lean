module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
# Global comparison to Laurent comparison

At a fixed Laurent pole, take a ladder of wires in each model, with
comparison at each rung. Compare bounded increasing sequences of
cuts via rung comparisons, and say their unions are paired. Close
under decreasing intersection.

Sizes, after projection to each duration slot, scale like on rungs.
Thus one can transfer inclusions. Also, flags given by bounded capture
through the two ladders (capture flags paired at each rung) compare,
because each level is a decreasing intersection of increasing unions.

Closing this flag pairing under decreasing meets respects the flag
operations, because convolution commutes with decreasing meets in
the pro-category. This lets us compare the jet flags themselves,
writing them as decreasing meets of their thickenings by depth.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
open _root_.CategoryTheory CategoryTheory BSD.SharedCat

section Closure

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- Close a relation under filtered meets. Small index types suffice. -/
inductive FilterMeet (p : L → M → Prop) : L → M → Prop
  | basic {x y} (h : p x y) : FilterMeet p x y
  | lim {ι : Type} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
      {x : ι → L} {y : ι → M} (dx : Antitone x) (dy : Antitone y)
      (h : ∀ i, FilterMeet p (x i) (y i)) :
      FilterMeet p (⨅ i, x i) (⨅ i, y i)

theorem FilterMeet.inf {p : L → M → Prop}
    (meet : ∀ {x y x' y'}, p x y → p x' y' → p (x ⊓ x') (y ⊓ y'))
    {x y x' y'} (h : FilterMeet p x y) (h' : FilterMeet p x' y') :
    FilterMeet p (x ⊓ x') (y ⊓ y') := by
  induction h with
  | lim a b _ ih =>
    rw [iInf_inf, iInf_inf]
    exact .lim (a.inf antitone_const) (b.inf antitone_const) ih
  | basic h =>
    induction h' with
    | lim a b _ ih =>
      rw [inf_iInf, inf_iInf]
      exact .lim (antitone_const.inf a) (antitone_const.inf b) ih
    | basic h' => exact .basic (meet h h')

end Closure

variable {C C' : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable [Category* C'] [Abelian C'] [Length C'] [Length.Complete C']
variable {P : ProCompletion C} {P' : ProCompletion C'} {R : Run P} {R' : Run P'} {h : ℝ}

structure Couple (W : Ladder R h) (W' : Ladder R' h) where
  scale : ℝ
  comp (n : ℕ) : Correspondence (Subobject (W.wire n)) (Subobject (W'.wire n))
  size_eq (n : ℕ) {x y} (p : (comp n).pair x y) : size y = scale * size x
  depth (n : ℕ) : (comp n).flags (W.depth n) (W'.depth n)

namespace Couple

variable {W : Ladder R h} {W' : Ladder R' h}
variable (K : Couple W W')

/-- Realized by increasing unions and bounded cuts. -/
@[expose] def BPair (x : Subobject (R.L h)) (x' : Subobject (R'.L h)) : Prop :=
  ∃ X X', W.Grows X ∧ W'.Grows X' ∧ W.Bounded X ∧ W'.Bounded X' ∧
    (∀ n, (K.comp n).pair (X n) (X' n)) ∧ x = W.join X ∧ x' = W'.join X'

lemma bpair_depth (t) : K.BPair (R.tail h t) (R'.tail h t) :=
  ⟨_, _, W.grows_depth t, W'.grows_depth t,
    W.tailed_depth t, W'.tailed_depth t, fun n => (K.comp n).level (K.depth n) _,
    (W.join_depth t).symm, (W'.join_depth t).symm⟩

variable {x y : Subobject (R.L h)} {x' y' : Subobject (R'.L h)}

lemma bpair_inf (hx : K.BPair x x') (hy : K.BPair y y') :
    K.BPair (x ⊓ y) (x' ⊓ y') := by
  obtain ⟨_,_,gx,gx',bx,bx',px,rfl,rfl⟩ := hx
  obtain ⟨_,_,gy,gy',by₀,by',py,rfl,rfl⟩ := hy
  exact ⟨_, _, gx.inf gy, gx'.inf gy', bx.inf by₀, bx'.inf by',
    fun n => (K.comp n).inf (px n) (py n),
    (W.join_inf gx gy by₀).symm, (W'.join_inf gx' gy' by').symm⟩

abbrev Pair := FilterMeet K.BPair

lemma pair_inf (hx : K.Pair x x') (hy : K.Pair y y') :
    K.Pair (x ⊓ y) (x' ⊓ y') :=
  hx.inf K.bpair_inf hy

lemma pair_depth (t) : K.Pair (R.tail h t) (R'.tail h t) :=
  .basic (K.bpair_depth t)

lemma pair_top : K.Pair ⊤ ⊤ := by
  rw [← R.tail_eq_top h le_rfl, ← R'.tail_eq_top h le_rfl]
  exact K.pair_depth _

lemma pair_bot : K.Pair ⊥ ⊥ := by
  rw [← R.iInf_tail h, ← R'.iInf_tail h]
  exact .lim (R.tail_anti _) (R'.tail_anti _) (K.pair_depth)

lemma size_image (hx : K.Pair x x') (d) :
    size (R'.image d x') = K.scale * size (R.image d x) := by
  induction hx with
  | basic hb =>
    obtain ⟨X,X',g,g',_,_,p,rfl,rfl⟩ := hb
    simp only [Ladder.join, Run.image_iSup]
    have t := tendsto_atTop_iSup ((R.image_mono d).comp g)
    have t' := tendsto_atTop_iSup ((R'.image_mono d).comp g')
    refine tendsto_nhds_unique_of_eventuallyEq ((continuous_size.tendsto _).comp t')
      (((continuous_size.tendsto _).comp t).const_mul _) (.of_forall fun n => ?_)
    simp only [Function.comp_apply, Ladder.size_image_view]
    rw [K.size_eq n (p n),
      K.size_eq n ((K.comp n).inf (p n) ((K.comp n).level (K.depth n) _)), mul_sub]
  | lim a b _ ih =>
    rw [R'.image_iInf _ b.directed_ge, R.image_iInf _ a.directed_ge]
    have t := tendsto_atTop_iInf ((R.image_mono d).comp_antitone a)
    have t' := tendsto_atTop_iInf ((R'.image_mono d).comp_antitone b)
    exact tendsto_nhds_unique_of_eventuallyEq ((continuous_size.tendsto _).comp t')
      (((continuous_size.tendsto _).comp t).const_mul _) (.of_forall ih)

lemma transfer (hx : K.Pair x x') (hy : K.Pair y y') (le : x ≤ y) : x' ≤ y' := by
  refine inf_eq_left.mp (R'.eq_of_size inf_le_left fun d => ?_)
  rw [K.size_image (K.pair_inf hx hy), K.size_image hx, inf_eq_left.mpr le]

variable {F G : ℝ → Subobject (R.L h)} {F' G' : ℝ → Subobject (R'.L h)}

/-- Flags with simultaneous bounded capture. -/
@[expose] def BFlags (F : ℝ → Subobject (R.L h)) (F' : ℝ → Subobject (R'.L h)) : Prop :=
  ∃ f f', W.Captures f F ∧ W'.Captures f' F' ∧ W.Tailed f ∧ W'.Tailed f' ∧
    ∀ n, (K.comp n).flags (f n) (f' n)

lemma bflags_depth : K.BFlags (R.tail h) (R'.tail h) :=
  ⟨_, _, W.captures_depth, W'.captures_depth, W.tailed_depth, W'.tailed_depth, K.depth⟩

lemma bflags_inf (hf : K.BFlags F F') (hg : K.BFlags G G') :
    K.BFlags (F ⊓ G) (F' ⊓ G') := by
  obtain ⟨_,_,c,c',t,t',p⟩ := hf
  obtain ⟨_,_,d,d',u,u',q⟩ := hg
  exact ⟨_, _, c.inf d u, c'.inf d' u',
    fun s => (t s).inf (u s), fun s => (t' s).inf (u' s),
    fun n => (K.comp n).flags_inf (p n) (q n)⟩

lemma bflags_conv {f : W.Flags} {f' : W'.Flags}
    (c : W.Captures f F) (c' : W'.Captures f' F')
    (p : ∀ n, (K.comp n).flags (f n) (f' n)) (hg : K.BFlags G G') :
    K.BFlags (combine F G) (combine F' G') := by
  obtain ⟨_,_,d,d',u,u',q⟩ := hg
  exact ⟨_, _, c.conv d u, c'.conv d' u', c.conv_tailed d u, c'.conv_tailed d' u',
    fun n => (K.comp n).conv (p n) (q n)⟩

lemma bflags_affine (hf : K.BFlags F F') (b : ℝ) {a : ℝ} (ha : 0 < a) :
    K.BFlags (fun t => F (b+a*t)) (fun t => F' (b+a*t)) := by
  obtain ⟨_,_,c,c',t,t',p⟩ := hf
  exact ⟨_, _, c.affine b ha, c'.affine b ha,
    fun _ => t _, fun _ => t' _,
    fun n => (K.comp n).affine (p n) b a ha⟩

abbrev Flags := FilterMeet K.BFlags

lemma left (hf : K.Flags F F') : Left F ∧ Left F' := by
  induction hf with
  | basic hb =>
    obtain ⟨_,_,c,c',_⟩ := hb
    exact ⟨c.left,c'.left⟩
  | lim _ _ _ ih => exact ⟨Left.iInf (fun i => (ih i).1), Left.iInf (fun i => (ih i).2)⟩

lemma level (hf : K.Flags F F') (s) : K.Pair (F s) (F' s) := by
  induction hf with
  | basic hb =>
    obtain ⟨f,f',c,c',t,t',p⟩ := hb
    rw [c.eq, c'.eq]
    refine .lim (fun _ _ h => W.join_mono (fun n => c.anti n h))
      (fun _ _ h => W'.join_mono (fun n => c'.anti n h)) (fun i => .basic ?_)
    exact ⟨_, _, c.grows i, c'.grows i, t i, t' i, fun n => (K.comp n).level (p n) _, rfl, rfl⟩
  | lim a b _ ih =>
    rw [iInf_apply, iInf_apply]
    exact .lim (fun _ _ h => a h _) (fun _ _ h => b h _) ih

lemma conv (hf : K.Flags F F') (hg : K.Flags G G') :
    K.Flags (combine F G) (combine F' G') := by
  induction hg with
  | lim a b _ ih =>
    rw [combine_iInf _ a.directed_ge, combine_iInf _ b.directed_ge]
    exact .lim (fun _ _ h => combine_mono le_rfl (a h))
      (fun _ _ h => combine_mono le_rfl (b h)) ih
  | @basic G G' hb =>
    rw [combine_comm, combine_comm F']
    induction hf with
    | lim a b _ ih =>
      rw [combine_iInf _ a.directed_ge, combine_iInf _ b.directed_ge]
      exact .lim (fun _ _ h => combine_mono le_rfl (a h))
        (fun _ _ h => combine_mono le_rfl (b h)) ih
    | basic hb' =>
      obtain ⟨_,_,c,c',_,_,p⟩ := hb
      exact .basic (K.bflags_conv c c' p hb')

lemma affine (hf : K.Flags F F') (b a : ℝ) (ha : 0 < a) :
    K.Flags (fun t => F (b+a*t)) (fun t => F' (b+a*t)) := by
  induction hf with
  | basic hb => exact .basic (K.bflags_affine hb b ha)
  | @lim _ _ _ _ x y dx dy _ ih =>
    rw [show (fun t => (⨅ i, x i) (b+a*t)) = (⨅ i, fun t => x i (b+a*t)) by funext; simp,
        show (fun t => (⨅ i, y i) (b+a*t)) = (⨅ i, fun t => y i (b+a*t)) by funext; simp]
    exact .lim (fun _ _ h _ => dx h _) (fun _ _ h _ => dy h _) ih

/-- Thicken by the depth flag scaled toward zero (thresholds scaled
toward infinity). -/
@[expose] def thicken (F : ℝ → Subobject (R.L h)) (a : Set.Ioi (0:ℝ)) :=
  combine F (fun t => R.tail h (a*t))

omit [Length.Complete C] in
lemma thicken_anti (F : ℝ → Subobject (R.L h)) : Antitone (thicken F) := by
  intro a b le
  refine combine_mono le_rfl (fun t => ?_)
  rcases le_total 0 t with ht|ht
  · exact R.tail_anti h (mul_le_mul_of_nonneg_right le ht)
  · rw [R.tail_eq_top h (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show 0 < a.val from a.2)) ht)]
    exact le_top

omit [Length.Complete C] in
lemma iInf_thicken (hf : Left F) : (⨅ a, thicken F a) = F := by
  funext t
  rw [iInf_apply]
  apply le_antisymm
  · rw [hf t]
    refine le_iInf₂ fun s hs => R.le_iff_image.mpr fun d => ?_
    obtain ⟨a,ha⟩ := exists_gt (max 0 (d/(t-s)))
    obtain ⟨ha,le⟩ := max_lt_iff.mp ha
    let u : Set.Ioi (0:ℝ) := ⟨a, ha⟩
    have hu : thicken F u t ≤ F s ⊔ R.tail _ d :=
      (combine_le _ _ _ s).trans (sup_le_sup le_rfl (R.tail_anti _
        ((div_lt_iff₀ (sub_pos.mpr hs)).mp le).le))
    have H := R.image_mono d ((iInf_le (fun a => thicken F a t) u).trans hu)
    rwa [R.image_sup, R.image_tail, sup_bot_eq] at H
  · refine le_iInf fun a => le_combine_iff.mpr fun s => ?_
    rcases le_total s t with le|le
    · exact (hf.anti le).trans le_sup_left
    · rw [R.tail_eq_top _ (mul_nonpos_of_nonneg_of_nonpos (le_of_lt a.2)
        (sub_nonpos.mpr le)), sup_top_eq]
      exact le_top

/-- Even without boundedness. -/
lemma of_captures {f : W.Flags} {f' : W'.Flags}
    (c : W.Captures f F) (c' : W'.Captures f' F')
    (p : ∀ n, (K.comp n).flags (f n) (f' n)) : K.Flags F F' := by
  rw [← iInf_thicken c.left, ← iInf_thicken c'.left]
  refine .lim (thicken_anti _) (thicken_anti _) (fun a => .basic (K.bflags_conv c c' p ?_))
  simpa only [zero_add] using K.bflags_affine K.bflags_depth 0 (show 0 < a.val from a.2)

@[expose] def cuts : Correspondence (Subobject (R.L h)) (Subobject (R'.L h)) where
  pair := K.Pair
  flags := K.Flags
  top := K.pair_top
  bot := K.pair_bot
  inf := K.pair_inf
  transfer := K.transfer
  level := K.level
  left := K.left
  affine := K.affine
  flags_inf := FilterMeet.inf K.bflags_inf
  conv := K.conv

lemma cuts_depth : K.cuts.flags (R.tail h) (R'.tail h) := .basic K.bflags_depth

end Couple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
