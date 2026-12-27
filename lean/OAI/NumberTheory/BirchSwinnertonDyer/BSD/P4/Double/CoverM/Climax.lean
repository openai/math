module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Cameo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Forest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Wider
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Solve

/-!
# Giving the cameo the stage

Ask one of three unary questions. Use the cameo by stacking
at each tip. Thus solve in Mist after growing. Descend and
move to the full block.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

section
variable {M : ModelPlan} {V : AxBlock ℝ Unit}

/-- Block of spares within V. -/
structure Stand (M : ModelPlan) (V : AxBlock ℝ Unit) where
  X : AxBlock ℝ Unit
  Z : ℕ → AxBlock ℝ Unit
  xok : M.Allows X
  zok (n) : M.Allows (Z n)
  xsub : X.Sub (.refl Unit) V
  zsub (n) : (Z n).s ⊆ V.s
  apart (n) : Disjoint (Z n).s X.s
  spread : Pairwise (fun n m => Disjoint (Z n).s (Z m).s)

lemma exists_stand (F : M.Forest) (hV : (F.plan M).Allows V) :
    Nonempty (Stand M V) := by
  obtain ⟨i,hi⟩ := hV.mem ()
  let b (n : ℕ) : AxBlock ℝ Unit := {
    k := ⟨fun _ => F.label (i,n),fun _ _ _ => rfl⟩
    s := M.pool (F.label (i,n))
    mem := fun _ => M.mem_pool _
  }
  have ok (n) : M.Allows (b n) :=
    ⟨fun _ => (F.label _).property, fun _ => Set.Subset.rfl⟩
  have sub (n) : (b n).s ⊆ V.s := by
    have t : F.pool (V.k ()) ⊆ V.s := hV.pool ()
    rw [← hi,F.pool_head] at t
    exact (Set.subset_iUnion (fun n => M.pool (F.label (i,n))) n).trans t
  have disj {n m} (ne : n ≠ m) : Disjoint (b n).s (b m).s :=
    M.pool_disjoint (F.label _).property (F.label _).property
      (fun e => ne (congrArg Prod.snd (F.label.injective (Subtype.ext e))))
  exact ⟨⟨b 0,fun n => b (n+1),ok _,fun _ => ok _,⟨sub _,fun _ => hi.symm⟩,
    fun _ => sub _,fun _ => disj (by omega),fun _ _ h => disj (by omega)⟩⟩

namespace Stand
variable (s : Stand M V) (n : ℕ)

def joint : AxBlock ℝ Ax where
  k := ⟨fun i => Sum.elim s.X.k (s.Z n).k (ofLex i), by
    have h : (s.Z n).k () ≠ s.X.k () :=
      Set.disjoint_iff_forall_ne.mp (s.apart n) ((s.Z n).mem ()) (s.X.mem ())
    intro i j e
    rcases axes i with rfl|rfl <;> rcases axes j with rfl|rfl <;> try rfl
    · exact (h e).elim
    · exact (h e.symm).elim⟩
  s := V.s
  mem := by
    intro i
    rcases axes i with rfl|rfl
    · exact s.zsub n ((s.Z n).mem ())
    · exact s.xsub.subset (s.X.mem ())

lemma joint_ok : M.Allows (s.joint n) := by
  constructor <;> intro i <;> rcases axes i with rfl|rfl
  · exact (s.zok n).mem ()
  · exact s.xok.mem ()
  · exact ((s.zok n).pool ()).trans (s.zsub n)
  · exact (s.xok.pool ()).trans s.xsub.subset

end Stand
end
end BSD.P4.Double.CoverM

end

noncomputable section

/-! ### Length bound -/

namespace BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short
open Germ

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

namespace Stage

def K (P : Stage N) := P.long.val / R.b

lemma K_pos (P : Stage N) : 0 < P.K :=
  div_pos (mul_pos (by norm_num) P.T_pos) R.b_pos

namespace Run
open Real

variable (r : P.Run b B) (s : Sonde R b B)
variable {w : α → Wrd Unit}

omit [R.World] in
open Sense in
private lemma prune (t : Cut (Ctrl b.u ℝ)) :
    Pruning ((pinPanel t).on s) ∅ (t.val s.i) := by
  rw [show (pinPanel t).on s = [(plate s).cut (archMark () t)] from ?_,
    plate_cut_archMark, STw.ordPin_apply]
  · convert Pruning.pin .nil (Finset.mem_univ ()) _ using 1 <;> simp
  · simp [pinPanel,iarch_eq]
    rfl

private lemma pin (t : Cut ℝ) (ht : t ≤ P.long) [Unique (w s.i).ι] :
    s.sense.len (Pin R B w r.width (r.mark t) s) ≤
      ENNReal.ofReal (P.K * exp (r.c s.i)) := by
  have p := prune s (r.mark t)
  have h := p.regular s.sense (w s.i)
  change s.sense.len ((Γ (QSlot _ ((pinPanel (r.mark t)).on s))).obj _) ≤ _
  rw [← ENNReal.ofReal_toReal (s.sense.len_slot_finite _ h _)]
  apply ENNReal.ofReal_le_ofReal
  rw [s.sense.len_slot_of_concentrated _ h (p.concentrated ..)]
  rw [(s.sense.eye_quoted_ite _).rr_empty p]
  simp only [Fintype.card_unique,pow_one,Nat.cast_one,mul_one]
  rw [K,mark,span_val,Response.Scale.times_apply,div_mul_eq_mul_div,mul_comm _ (_ * _)]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ R.b_pos.le
  split
  · rw [mul_zero]; exact mul_nonneg P.long.property (exp_pos _).le
  · rw [mul_one]; exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

private lemma wire [Unique (w s.i).ι] (d : Direct N.catalog b B w)
    (hw : d.cost ≤ r.width.width ()) :
    s.sense.len (Wire R B w r.width s) ≤ ENNReal.ofReal (P.K * exp (r.c s.i)) := by
  have hd : r.width.width () + d.cost ≤ (r.mark P.long).val := by
    rw [r.long_mark]
    exact add_le_add le_rfl hw
  obtain ⟨g,_,ret⟩ := (d.lsm hw hd).exists_ret
  have : IsSplitMono (Germ.read R B w r.width (r.mark P.long) s) := .mk' ⟨g s,congrFun ret s⟩
  exact (s.sense.len.len_le_of_mono (Germ.read R B w r.width (r.mark P.long) s)).trans
    (r.pin s _ le_rfl)

lemma lenY :
    s.sense.len (r.wireY s) ≤ ENNReal.ofReal (P.K * exp (r.c s.i)) :=
  r.wire s r.dirY r.costY

lemma lenC :
    s.sense.len (r.wireC s) ≤ ENNReal.ofReal (P.K * exp (r.c s.i)) :=
  r.wire s r.dirC r.costC

lemma lenP :
    s.sense.len (r.pinY P.short s) ≤ ENNReal.ofReal (P.K * exp (r.c s.i)) :=
  r.pin s _ (P.short_le_mid.trans P.mid_le_long)

end Run
end Stage

/-! ### Descending the three answers -/

namespace Query
variable {V : α → AxBlock ℝ Unit} {sub : ∀ i, (B i).s ⊆ (V i).s}
variable {X Y : Token R b B}

lemma take_section {g : Y.obj ⟶ X.obj}
    (lift : Y.rig.Lift X.rig g)
    (h : ((sectionQ X Y g).grow sub).Mist) :
    (Y.grow sub).rig.LSE (X.grow sub).rig ((Seen.grow id sub).map g) := by
  apply Rig.descend_lse (Y.grow sub).represented (X.grow sub).represented
  simp only [Mist, grow, Token.grow, sectionQ, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨(lift.push _).misty, h⟩

lemma take_retraction {g : Y.obj ⟶ X.obj}
    (lift : Y.rig.Lift X.rig g)
    (h : ((retractionQ X Y g).grow sub).Mist) :
    (Y.grow sub).rig.LSM (X.grow sub).rig ((Seen.grow id sub).map g) := by
  apply Rig.descend_lsm (Y.grow sub).represented (X.grow sub).represented
  simp only [Mist, grow, Token.grow, retractionQ, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact ⟨(lift.push _).misty, h⟩

lemma take_exact {g : X.obj ⟶ Y.obj}
    (h : ((exactQ X Y g).grow sub).Mist) :
    (X.grow sub).rig.Lift (Y.grow sub).rig ((Seen.grow id sub).map g) := by
  apply Rig.descend_lift (X.grow sub).represented (Y.grow sub).represented
  simp only [Mist, grow, Token.grow, exactQ, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp] at h
  obtain ⟨_,h,rfl⟩ := h
  exact h

end Query

/-! ### Asking the questions -/

namespace Stage.Run

variable (r : P.Run b B)

inductive Asked : Query R b B → Prop
  | short : Asked r.qShort
  | mid : Asked r.qMid
  | comparator (g) (hg : r.Compatible g) : Asked (r.qComparator g)

variable {r} {q : Query R b B}

lemma len (h : r.Asked q) (s : Sonde R b B) :
    s.sense.len (q.D.obj s) ≤ ENNReal.ofReal (P.K * Real.exp (r.c s.i)) := by
  cases h
  · exact r.lenP s
  · exact r.lenY s
  · exact r.lenC s

variable {β : Type} {b' : Budget β} {Z : β → AxBlock ℝ Unit} {D : β → AxBlock ℝ Ax}

lemma viaTimes {B' : β → AxBlock ℝ Unit} (j : Foyer Z B' D) (H : Token R b' Z)
    {X} {u v : Rig (saw R b' B') X} (h : u.Same v) :
    (H.rig.times (Core.Paired.fork j) v).Same (H.rig.times (Core.Paired.fork j) u) :=
  (H.rig.lIso_refl.tensor _ h.same_symm).congr
    ((Seen.tensor (Core.Paired.fork j)).map_id H.obj X)

-- The asked questions pull back to asked questions for the pulled run,
-- up to sameness of rigs.
lemma use_trial (h : r.Asked q)
    (f : β → α) (l : (b.comp f).LinLe b') (lt : b'.Light)
    {j : Foyer Z (B ∘ f) D} {H : Token R b' Z} {e}
    (t : (r.pull f l lt).Trials j H e) :
    ((q.pull f l.le).tensor (Core.Paired.fork j) H).Approx e := by
  have y := viaTimes j H (r.pullY f l lt)
  cases h with
  | short =>
    obtain ⟨x,hx,n⟩ := t.short
    exact ⟨x,hx.replace (viaTimes j H (r.pullP f l lt P.short)) y,n⟩
  | mid =>
    obtain ⟨x,hx,n⟩ := t.mid
    exact ⟨x,hx.replace (viaTimes j H (r.pullP f l lt P.mid)) y,n⟩
  | comparator g hg =>
    obtain ⟨x,hx,n⟩ := t.comparator _ (r.compatible_pull f l lt hg)
    exact ⟨x,hx.replace (viaTimes j H (r.pullE f l lt)) (viaTimes j H (r.pullC f l lt)),n⟩

end Stage.Run

/-! ### Putting it together -/

namespace Stage.Cameo

variable (a : P.Cameo)
variable {V : α → AxBlock ℝ Unit} (s : ∀ i, Stand N.toModelPlan (V i))

abbrev X := fun i => (s i).X
abbrev Z := fun i => (s i).Z

lemma inside : Core.Widen.Inside (X s) V := fun i => (s i).xsub

lemma fork (i j) : Forked (Z s i j).s (X s i).s (V i).s :=
  ⟨(s i).zsub j,(s i).xsub.subset,(s i).apart j⟩

section
variable {β : Type} {b' : Budget β} (f : β → α) (j : β → ℕ)

abbrev minor := fun i => Z s (f i) (j i)
abbrev joint := fun i => (s (f i)).joint (j i)

lemma foyer : Foyer (minor s f j) (X s ∘ f) (joint s f j) where
  spare _ := ⟨(s _).zsub _,fun _ => rfl⟩
  active _ := ⟨(s _).xsub.subset,fun _ => rfl⟩
  disjoint _ := (s _).apart _

/-- Two-axis and final support sets are the same. Seeing depends only on supports. -/
lemma support {q : Query R b' (X s ∘ f)} {H : Token R b' (minor s f j)} {e}
    (h : (q.tensor (Core.Paired.fork (foyer s f j)) H).Approx e) :
    (q.tensor (U := V ∘ f) (fun _ => fork s _ _) H).Approx e :=
  h

end

include a in
lemma win {r : P.Run b (X s)} {q} (h : r.Asked q) :
    (q.grow (Core.Widen.sub (inside s))).Mist := by
  refine a.deal.solve q V _ (Z s) r.c.val r.c.lin P.K P.K_pos.le (Run.len h) r.light
    (fun i => (s i).spread) (fork s) (fun i => (s i).zok) ?_
  intro β b' f j l z t
  exact support s f j (Run.use_trial h f l z.light (a.trials _ z
    (foyer s f j) ⟨z.light, fun _ => (s _).joint_ok _⟩ t))

include a in
public theorem goal (v : P.Run b V) (F : N.toModelPlan.Forest)
    (h : ∀ i, (F.plan N.toModelPlan).Allows (V i)) : v.Goal := by
  let s i := (exists_stand F (h i)).some
  let r : P.Run b (X s) := v.move ⟨v.light, fun _ => (s _).xok⟩
  obtain ⟨g,hg,ok⟩ := r.queryable
  exact r.wider (inside s) v.toSeat
    (Query.take_section (r.dirY.lift ..) (a.win s (r := r) .short))
    (Query.take_retraction (r.dirY.lift ..) (a.win s (r := r) .mid)) ok
    (Query.take_exact (a.win s (.comparator g hg)))

end Stage.Cameo
end BSD.P4.Double.CoverM

end
end OAI.NumberTheory.BirchSwinnertonDyer
