import OAI.Geometry.Skein.Lee.ResolutionCube
import OAI.Geometry.Skein.Projection.CrossingOrientation
import OAI.Geometry.Skein.Projection.MarkedCrossings

/-!
The order by sheared depth identifies a distinguished crossing in a braid word and its marked
resolution.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
variable {n : ℕ} {A B C : OrientedBoundary} {x : Word A B} {l c r h a b : ℝ} {S : OrientedCurve}

def depthRank (P:Set TransversePlane) (h:ℝ) (z:TransversePlane):=Nat.card {u∈P|shearedDepth h u<shearedDepth h z}

lemma rank_eq {n : ℕ} {f : Fin n→TransversePlane} {P : Set TransversePlane} {p : Permutation n}
   (e : P = range f)
   (s : RanksBy (shearedDepth h∘f) p) (i : Fin n) :
    depthRank P h (f i) = (p i).val := by
 have u : Function.Injective f := fun j k t =>
    p.injective (le_antisymm (not_lt.mp fun x => ((s _ _).mpr x).ne (congrArg (shearedDepth h) t.symm))
      (not_lt.mp fun x => ((s _ _).mpr x).ne (congrArg (shearedDepth h) t)))
 have v: BijOn (f ∘ p.symm) {j:Fin n|j<p i} {z∈ P| shearedDepth h z<shearedDepth h (f i)}:=by
   refine ⟨fun j t => ⟨e ▸ mem_range_self _, (s _ _).mpr (by rw [p.apply_symm_apply];exact t)⟩,
     (u.comp p.symm.injective).injOn, ?_⟩
   rintro z ⟨t, w⟩
   obtain ⟨j, rfl⟩ := e ▸ t
   exact ⟨_, (s _ _).mp w, by simp⟩
 exact (Nat.card_congr (v.equiv _).symm).trans ((show Nat.card {j : Fin n // j.val < (p i).val} =
       _ from
     Nat.card_eq_fintype_card).trans (Fintype.card_fin_lt_of_le (p i).isLt.le))

lemma card_fiber {f} (t : OrderedFiber S l A f) :
   Nat.card (S.fiber l) = A.n :=
   (Nat.card_congr (show Fin A.n≃(S.fiber l) from Equiv.ofBijective
    (fun i => ⟨_, t.mem i⟩) ⟨fun _ _ e => t.strictMono_y.injective (congrArg (fun z => z.val.1) e),
        fun z =>
          let ⟨i, g⟩ := (t.range_eq_fiber ▸ z.prop : z.val ∈ range f)
          ⟨i,Subtype.ext g⟩⟩).symm).trans (by simp)

lemma braid_append {y : Word B C}
    (h : x.Braid)(g : y.Braid) :
    (x.cat y).Braid := by
  induction x with
  | nil=> exact g
  | cons _ _ w=>exact ⟨h.1,w h.2 g⟩

lemma braid_of_fixed_width (p : ReadsMovie S l r x)
   (t : ∀c ∈ Icc l r, Nat.card (S.fiber c) = n) : x.Braid := by
 unfold ReadsMovie at p; generalize x.localStates x.basedComplex.baseState.val = u at p
 induction p with
 | @box A B l r y v i=>
   have q := v.ends
   have k : A.n = B.n := by
      rw [←card_fiber q.2.1.choose_spec, ←card_fiber q.2.2.choose_spec,
          t _ (left_mem_Icc.mpr q.1.le), t _ (right_mem_Icc.mpr q.1.le)]
   cases v
   exacts [trivial, ⟨k, trivial⟩]
 | chain u s h k =>
   exact braid_append (h (fun _ i => t _ (Icc_subset_Icc le_rfl s.ends.1.le i)))
      (k (fun _ i => t _ (Icc_subset_Icc u.ends.1.le le_rfl i)))

/-- Adjacent in the linearly tilted layer. -/
structure RankedCrossing (L : FramedCurve) (c h : ℝ) (e : Bool) (k : ℕ) (y z : TransversePlane) :
    Prop where
 lower_mem : y ∈ L.fiber c
 upper_mem : z ∈ L.fiber c
 eq_y : y.1 = z.1
 depth_lt : y.2 < z.2
 orientation : decide (L.slope (c, y) > L.slope (c, z)) = e
 distinct_y : ∀t ∈ L.fiber c, t ≠ y→ t ≠ z →
    (shearedDepth h y < shearedDepth h t ↔ shearedDepth h z < shearedDepth h t)
 rank_eq : depthRank (L.fiber c) h y = k

namespace RankedCrossing
variable {y z : TransversePlane} {L : FramedCurve} {e : Bool} {k : ℕ}

lemma ne (s : RankedCrossing L c h e k y z) : y ≠ z := fun m => s.depth_lt.ne (congrArg _ m)

lemma not_separated (s : RankedCrossing L c h e k y z) : ¬ L.separated c :=
 fun w => s.ne (w s.lower_mem s.upper_mem s.eq_y)

lemma singular (s : RankedCrossing L c h e k y z) : ¬RegularFiber L.curve c :=
  fun d => s.not_separated (regularFiber_params d).2

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {o : J}
open Lee.Diagram.Position

include n in
lemma identifies_crossing {i : Position n} {g : Bool} {u v}
    (w : SingularFiber (σ o).curve a c b ⟨n+2, u⟩ ⟨n+2, v⟩)
    (m : CrossingLimits i g w.left w.right)
    (pin : GenericFiberAt σ o c)
    (s : RankedCrossing (σ o) c h e k y z) :
    g = e ∧
     (w.left.graph c i.top = y ∧ w.left.graph c i.bot = z ∨
      w.left.graph c i.top=z ∧ w.left.graph c i.bot=y):=by
 let t := w.left.graph c i.top
 let d := w.left.graph c i.bot
 have j : t ≠ d := m.inj.ne i.top_ne_bot
 have a := w.left.limit_mem i.top
 have b := w.left.limit_mem i.bot
 have u := (pin.generic.crossing y z s.lower_mem s.upper_mem s.ne s.eq_y).2
 have k : t = y ∨ t = z := or_iff_not_imp_left.mpr fun e => of_not_not fun g =>
    u t a e g d b j.symm m.eq_y.symm
 have l : d = y ∨ d = z := or_iff_not_imp_left.mpr fun e => of_not_not fun g =>
    u d b e g t a j m.eq_y

 have x : (σ o).slope (c, t) > (σ o).slope (c, d) :=
  slope_order _ w.lower _ _ (Fin.lt_def.mpr (Nat.lt_succ_self _)) m.eq_y pin
      (fun _ h e => s.not_separated (pin.generic.fold _ h e).2.2.2) j
 rw [←m.depth_order, ←s.orientation]
 change decide (t.2 < d.2) = _ ∧ _
 obtain (k|k) := k
 · have b : d = z := l.resolve_left fun f => j (k.trans f.symm)
   rw [←k, ←b]
   exact ⟨(decide_eq_true (k.symm ▸ b.symm ▸ s.depth_lt)).trans (decide_eq_true x).symm,
      .inl ⟨rfl, rfl⟩⟩
 have b : d = y := l.resolve_right fun f => j (k.trans f.symm)
 rw[←k, ←b]
 exact ⟨(decide_eq_false (show d.2 < t.2 from b.symm ▸ k.symm ▸ s.depth_lt).not_gt).trans
   (decide_eq_false x.not_gt).symm, .inr ⟨rfl, rfl⟩⟩

lemma rankTo {i : Position n} {g : Bool} {u v} {p}
    (w : SingularFiber (σ o).curve a c b ⟨n+2, u⟩ ⟨n+2, v⟩)
    (m : CrossingLimits i g w.left w.right)
    (pin : GenericFiberAt σ o c)
    (s : RankedCrossing (σ o) c h e k y z)
    (r : DepthOrder (σ o).curve h a (A := ⟨_, u⟩) p)
    (l : ∀x ∈ Icc a c, DistinctDepth (σ o).curve h x) :
    g = e ∧ ∃ (d : Position n) (f : Permutation n), Permutation.ExtendsAcrossPair i d f p ∧ d.val =
      k := by
 obtain ⟨_, a⟩ := identifies_crossing w m pin s
 refine ⟨‹g = e›, ?_⟩
 let v := w.left.graph c
 have tr : RanksBy (shearedDepth h ∘ v) p := by
    intro j k
    by_cases h' : j = k
    · simp[h']
    exact w.left.at_c p (uIcc_of_lt w.lower ▸ l) r _ _ (m.inj.ne h')
 obtain ⟨d, f⟩ :=
   exists_rank (v := shearedDepth h ∘ v ∘i.skipPair) (fun _ _ t => Position.injective i (m.inj
    (l _ (right_mem_Icc.mpr w.lower.le) (w.left.limit_mem _) (w.left.limit_mem _) t)))
 have t : ∀j, v (i.skipPair j) ≠ y ∧ v (i.skipPair j) ≠ z := by
    intro j
    have b := m.inj.ne (not_top i j)
    have c := m.inj.ne (not_bot i j)
    rcases a with ⟨k,g⟩|⟨k,g⟩ <;> rw [←k,←g]
    exacts[⟨b, c⟩, ⟨c, b⟩]
 obtain ⟨r, n⟩ := concatState_insert d p i
     (fun a b => (f _ _).symm.trans (tr ..)) (by
    intro j
    rw [←tr, ←tr]
    have g := s.distinct_y _ (w.left.limit_mem (i.skipPair _)) (t j).1 (t j).2
    rcases a with ⟨r,q⟩|⟨r,q⟩ <;> rw[←r,←q]at g
    exacts [g, g.symm])
 refine ⟨_, _, n, ?_⟩
 rw [←s.rank_eq]
 have ex:shearedDepth h y<shearedDepth h z:=by unfold shearedDepth; rw [s.eq_y];exact add_lt_add_right s.depth_lt _
 have j := n.pair (.inl rfl)
 have b := n.pair (.inr rfl)
 rcases a with ⟨a,l⟩|⟨a,l⟩ <;>rw [←a,←l] at ex
 · erw[←a, MarkedCrossings.rank_eq m.fiber_eq_range tr]
   have g := (tr ..).mp ex
   change (_ : ℕ) = ((p (_ : Fin (_ +2))).val)
   simp only [Fin.lt_def, top, bot, Fin.ext_iff] at g j b ⊢; omega
 erw[←l, MarkedCrossings.rank_eq m.fiber_eq_range tr]
 have g := (tr ..).mp ex
 change (_ : ℕ) = ((p (_ : Fin (_ +2))).val)
 simp only [Fin.lt_def, top, bot, Fin.ext_iff] at g j b ⊢; omega

end RankedCrossing
end MarkedCrossings

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedCurve} {o : J}
 {n : ℕ} {A B C : OrientedBoundary} {x : Word A B} {l c r h a b : ℝ}

lemma isolate_step {p : ReadsMovie (σ o).curve l r x}
    (pin : GenericFiberAt σ o c)
    (m : c ∈ Ioo l r) :
    ∃ (X Y : OrientedBoundary) (u : Word A X)(j : Word X Y)(v : Word Y B) (a b : ℝ),
     ReadsMovie (σ o).curve l a u ∧
     ElementaryStrip (σ o).curve a b j ∧ c ∈ Ioo a b ∧
     ReadsMovie (σ o).curve b r v ∧ u.cat (j.cat v) = x := by
 obtain ⟨U, t, g⟩ := pin.generic_event.stableStep

 have u := regular_cofinite p
 have cl : ∀ᶠd in 𝓝[≠] c, d ∈ U∩Ioo l r ∧ RegularFiber (σ o).curve d := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds t,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds m.1 m.2), u.filter_mono
        (nhdsNE_le_cofinite c)] with d i j q using ⟨⟨i, j⟩, q j⟩
 obtain ⟨a, ⟨⟨a', al⟩, ah⟩, (w : a < c)⟩ :=
   ((cl.filter_mono (nhdsLT_le_nhdsNE _)).and self_mem_nhdsWithin).exists
 obtain ⟨b, ⟨⟨b', bl⟩, bh⟩, (z : c < b)⟩ :=
   ((cl.filter_mono (nhdsGT_le_nhdsNE _)).and self_mem_nhdsWithin).exists
 obtain ⟨_, _, _, j⟩ := g _ a' _ b' (w.trans z) ah bh
 have t := j.self_of_nhds
 obtain ⟨X, u, v, _, _, pq, q, rfl, _⟩ := p.split continuousOn_const al.1 al.2 ah
 obtain ⟨Y, q, v, _, _, d, f, rfl, _⟩ := q.split continuousOn_const (w.trans z) bl.2 bh
 cases d.ends.2.1.choose_spec.boundary_eq t.ends.2.1.choose_spec
 cases d.ends.2.2.choose_spec.boundary_eq t.ends.2.2.choose_spec
 cases d.read.word_eq t.reads
 exact ⟨_, _, _, _, _, _, _, pq.read, t, ⟨w, z⟩, f.read, rfl⟩

variable {n' : ℕ} {D : Set ℝ}
open Lee.Diagram.Position

private lemma realizes_marked_crossing_of_split {i : Position n} {e u v h y z k f p q hy}
  (d : RankedCrossing (σ o) c h f k y z)
  (pin : GenericFiberAt σ o c)
  (j : c ∈ D)
  (a₁ : Word A ⟨_, u⟩)(a₂ : Word ⟨_, v⟩ B)
  (r₁ : ReadsMovie (σ o).curve l a a₁)
  (w : SingularFiber (σ o).curve a c b ⟨_, u⟩ ⟨_, v⟩)
  (r₂ : RealizesStep (.cross i e u v hy) w)
  (r₃ : ReadsMovie (σ o).curve b r a₂)
  (lp : ∀y ∈ Icc l r, DistinctDepth (σ o).curve h y)
  (p₁ : DepthOrder (σ o).curve h l (A := A) p)
  (p₂ : DepthOrder (σ o).curve h r (A := B) q)
  (s : ∀y ∈ Icc l r, Nat.card ((σ o).fiber y) = n') :
  let y := a₁.cat ((singletonWord (.cross i e u v hy)).cat a₂)
  Word.DistinguishedCrossing p q f k y (fun j => mask D (σ o).curve l r y j c) := by
 let z := a₁.cat ((singletonWord (.cross i e u v hy)).cat a₂)
 have rm : ReadsMovie (σ o).curve a b (singletonWord (.cross i e u v hy)) :=
   (ElementaryStrip.box w r₂).reads
 have sb : Icc b r ⊆ Icc l r := Icc_subset_Icc (r₁.ends.1.trans rm.ends.1).le le_rfl
 have sa : Icc l a ⊆ Icc l r := Icc_subset_Icc le_rfl (rm.ends.1.trans r₃.ends.1).le
 have lay : ∀t ∈ Icc a b, DistinctDepth (σ o).curve h t :=
   fun _ y => lp _ (Icc_subset_Icc r₁.ends.1.le r₃.ends.1.le y)
 obtain ⟨m, d₁⟩ :=
   exists_depth_order rm.ends.2.1.choose_spec (lay _ (left_mem_Icc.mpr rm.ends.1.le))
 obtain ⟨m', d₂⟩ :=
   exists_depth_order rm.ends.2.2.choose_spec (lay _ (right_mem_Icc.mpr rm.ends.1.le))
 obtain ⟨rfl, x', k', leg, rfl⟩ := d.rankTo w r₂ pin d₁
      (fun _ y => lay _ (Icc_subset_Icc le_rfl w.upper.le y))
 obtain ⟨_, t, rfl⟩ := rm.order lay d₁ d₂
 let i' := singletonWord (.cross i e u v hy)
 have rs (g : (i'.cat a₂).State) : (firstState (i'.firstState a₂ g)).1 = (firstState g).1 := by
   have h := (i'.pair_components a₂ g).2.2
   change (Word.cons _ _).localStates _ = _ at h
   simp only [i', singletonWord, Word.localStates, List.cons_append, List.cons.injEq,
       LocalState.mk.injEq, heq_eq_eq] at h

   exact congrArg (fun a => a.1) h.1.2.2.2.symm
 have y : (fun m => mask D (σ o).curve l r z m c) =
     Word.resolutionBit (i := i) (e := e) (t := hy) a₁ a₂ := by
     funext m; unfold z
     rw [mask_append D r₁ (rm.append r₃), ite_eq_right w.lower.not_gt, mask_append D rm r₃,
        ite_eq_left w.upper]
     erw[mask_at_crossing D w rfl j]
     exact rs _
 dsimp only; rw[y]
 exact Word.DistinguishedCrossing.of a₁ a₂
    (braid_of_fixed_width r₁ (fun _ y => s _ (sa y))) (braid_of_fixed_width r₃ (fun _ y => s _ (sb y)))
    (r₁.order (fun _ y => lp _ (sa y)) p₁ d₁) t (r₃.order (fun _ y => lp _ (sb y)) d₂ p₂) leg

lemma realizes_marked_crossing {D : Set ℝ} {y z h e k p q}
   (d : RankedCrossing (σ o) c h e k y z)
   (pin : GenericFiberAt σ o c)
   (j : c ∈ D)
   (lp : ∀y ∈ Icc l r, DistinctDepth (σ o).curve h y)
   (p₁ : DepthOrder (σ o).curve h l (A := A) p)
   (p₂ : DepthOrder (σ o).curve h r (A := B) q)
   (s : ∀y ∈ Icc l r, Nat.card ((σ o).fiber y) = n')
   (v : c ∈ Ioo l r)
   (t : ReadsMovie (σ o).curve l r x) :
    Word.DistinguishedCrossing p q e k x (fun i => mask D (σ o).curve l r x i c) := by
 obtain ⟨X, Y, u, i, g, a, b, f, E, H, w, rfl⟩ := isolate_step (p := t) pin v
 cases E with
 | regularStrip y => exact (d.singular ⟨_,_,y.sorted c (Icc_subset_uIcc (Ioo_subset_Icc_self H)) H.2.ne⟩).elim
 | @box _ _ m step r =>
   cases m.unique_singular (Ioo_subset_Icc_self H) d.singular
   cases step
   · exact (d.not_separated (FoldLimits.separated r pin)).elim
   · exact (d.not_separated (FoldLimits.separated r pin)).elim
   exact realizes_marked_crossing_of_split d pin j u g f m r w lp p₁ p₂ s

end MarkedCrossings

end

end OAI.Geometry.Skein.Projection
