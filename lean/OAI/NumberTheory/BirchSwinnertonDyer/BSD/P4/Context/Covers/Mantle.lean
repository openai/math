module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tremor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RollWorks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-! ## Quilt -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

variable {x y z' : Wrd ↥s} {g : h.Lock} {u v : h.solo.T}

private lemma Grip.both {w : Wrd ↥s} (a : Grip g u x y) (b : Grip g v w z') :
    Grip g (u+v) (x*w) (y*z') := by
  obtain ⟨r,a,i⟩ := a.right w
  obtain ⟨s,b,j⟩ := b.left y
  exact ⟨_,a.comp b,by rw [depict_comp r s, i.before]; exact j⟩

abbrev Quilt (h : C.Covers G s) := Leg.Coat h.solo.b ↥s

abbrev narrow (d : ℝ) (m : P3.Slope) := Real.log m.hi - Real.log m.lo < d

def Thick (d : ℝ) (q : Quilt h) :=
  0 ≤ q.fee ∧ ∀ m, narrow d m →
    ∃ p : Quilt h, 0 ≤ p.fee ∧ WW.Matched m (p.satin ()).word (q.satin ()).word

variable {d : ℝ}

private def CoversLeg (d : ℝ) (u : h.solo.T) :=
  ∃ q : Quilt h, Thick d q ∧ u ≤ q.fee

private lemma no_fee : CoversLeg d (0 : h.solo.T) := by
  let q : Quilt h := .one ..
  exact ⟨q,⟨le_refl 0,fun _ _ => ⟨q,le_refl 0,.one⟩⟩,le_refl 0⟩

private lemma mul_fee (p q : Quilt h) : (p.mul q).fee = p.fee + q.fee :=
  LegTwist.ext (add_zero _).symm rfl
private lemma add_fee (a : CoversLeg d u) (b : CoversLeg d v) :
    CoversLeg d (u+v) := by
  obtain ⟨p,⟨i,a⟩,le⟩ := a
  obtain ⟨q,⟨j,b⟩,ge⟩ := b
  refine ⟨p.mul q, ⟨mul_fee p q ▸ add_nonneg i j, fun m r => ?_⟩,
    mul_fee p q ▸ add_le_add le ge⟩
  obtain ⟨t,i,w⟩ := a m r
  obtain ⟨s,j,z⟩ := b m r
  exact ⟨t.mul s,mul_fee t s ▸ add_nonneg i j,w.mul z⟩

private lemma n_fee (a : CoversLeg d u) (n : ℕ) : CoversLeg d (n • u) := by
  induction n with
  | zero => rw [zero_smul]; exact no_fee
  | succ n i => rw [succ_nsmul]; exact add_fee i a

private abbrev light (h : C.Covers G s) : h.solo.b.Light :=
  Budget.light_finite _

private abbrev unitBand (i : ↥s) (a b : ℝ) : h.solo.T :=
  LegTwist.oneLeg i (ClosedLeg.band (light h) (.const _ a) (.const _ b))

private abbrev qpair (i : ↥s) (a b : ℝ) : Quilt h :=
  .pair (light h) i (.const _ a) (.const _ b)

private lemma pair_fee (i : ↥s) (a b : ℝ) :
    (qpair (h := h) i a b).fee = unitBand i a b := by
  refine LegTwist.ext rfl ?_
  funext j
  by_cases e : j = i <;> simp [unitBand,qpair,e]

private lemma pair_nn (i : ↥s) {a b : ℝ} (l : a ≤ b) :
    0 ≤ (qpair (h := h) i a b).fee := by
  rw [pair_fee]
  exact map_nonneg (LegTwist.oneLeg i) (fun _ => Leg.band_nonneg.mpr l)

private lemma band_fee (i : ↥s) (a b : ℝ) :
    CoversLeg d (unitBand (h := h) i a b) := by
  let c := max (max a b) (a + d)
  have ab : a ≤ c := le_max_of_le_left (le_max_left ..)
  refine ⟨qpair i a c, ⟨pair_nn _ ab, ?_⟩, ?_⟩
  · intro m r
    obtain ⟨t,g,f⟩ := exists_between (show a - Real.log m.lo < c - Real.log m.hi by
      unfold narrow at r; linarith [show a + d ≤ c from le_max_right ..])
    refine ⟨qpair i t t,pair_nn _ le_rfl,WW.Matched.mul (.ins ?_) (.ins ?_)⟩
    · exact (sub_lt_iff_lt_add.mp g).le
    · exact (lt_sub_iff_add_lt.mp f).le
  · rw [pair_fee]
    exact (LegTwist.oneLeg i).monotone' (fun _ => Leg.band_mono le_rfl
      (le_max_of_le_left (le_max_right ..)))

private lemma rewind {m : ℝ} (r : Quiver m x y) :
    ∃ u : h.solo.T, CoversLeg d u ∧ Grip h.openLock u y x := by
  have := h.solo.standard
  induction r with
  | base =>
    exact ⟨0,no_fee,_,h.solo.station.id Gate.wf_glob (h.validSolo _),depict_id _⟩
  | mul _ _ i j =>
    obtain ⟨u,s,a⟩ := i
    obtain ⟨v,t,b⟩ := j
    exact ⟨_,add_fee s t,a.both b⟩
  | @ins a i c e l _ =>
    refine ⟨_, ?_, _, h.solo.works_height (light h) a i
      (.const _ c) (.const _ e) (.inl fun _ => l), ?_⟩
    · apply n_fee
      unfold ClosedLeg.run
      split <;> exact band_fee ..
    · exact Tip.clear_mk.mpr ⟨rfl,fun _ _ => HEq.rfl⟩

lemma Quiver.refund (d : ℝ) {m : ℝ} (r : Quiver m x y) (g : h.Lock) (T : h.solo.T) :
    ∃ q : Quilt h, Thick d q ∧ ∃ f : Licence g y T x (T+q.fee), f.tip.Clear := by
  obtain ⟨_,⟨q,a,b⟩,i⟩ := rewind (h := h) (d := d) r
  obtain ⟨f,t⟩ := i.permit (B := T + q.fee) (add_le_add le_rfl b)
  exact ⟨q,a,f.peep _,t⟩

abbrev coated (q : Quilt h) (x : Wrd ↥s) := x * (q.satin ()).word

def gift (q : Quilt h) (g : h.Lock) (x : Wrd ↥s) {T U}
    (l : T + -q.fee ≤ U) : Licence g x T (coated q x) U := by
  let w := h.solo.works_wrap q (h.validSolo x)
  exact (show Licence h.openLock x T (coated q x) U from
    ⟨_,_,w.single (),w.has,l⟩).peep g

lemma gift_increase (q : Quilt h) (g : h.Lock) (x : Wrd ↥s) {T U}
    (l : T + -q.fee ≤ U) :
    ∃ a : Licence g (coated q x) U x (U+q.fee), ((gift q g x l).comp a).tip.Clear := by
  have w := h.solo.works_peel q (h.validSolo x)
  let a : Licence h.openLock (coated q x) U x (U+q.fee) :=
    ⟨_,_,w.single (),w.has,le_rfl⟩
  refine ⟨a.peep g,Tip.clear_mk.mpr ⟨rfl,fun p r => heq_of_eq ?_⟩⟩
  erw [WOp.mat_comp]
  change (q.peel (fun _ => x) ()).mat p r * (q.wrap (fun _ => x) ()).mat p r = _
  erw [Leg.Coat.mat_peel,Leg.Coat.mat_wrap,Leg.Satin.perm_mul_perm]
  simp

private abbrev addColumn (a b : Shape) : Tip s :=
  ⟨a,a.prod b,fun _ _ => Matrix.of fun i j => if i.1 = j then 1 else 0⟩

private lemma gift_tip (q : Quilt h) (g : h.Lock) (x : Wrd ↥s) {T U}
    (l : T + -q.fee ≤ U) :
    (gift q g x l).tip = addColumn x.ι (q.satin ()).word.ι := by
  refine Tip.eq.mpr ⟨rfl,rfl,fun p r => heq_of_eq ?_⟩
  ext i j
  change Leg.Satin.perm _ (q.perm (fun _ => x) ()).symm i j = _
  rw [Leg.Satin.perm_apply, Matrix.of_apply]
  exact if_congr (Equiv.eq_symm_apply ..) rfl rfl

lemma gift_same (q q' : Quilt h) (g g' : h.Lock) (x x' : Wrd ↥s) {T U T' U'}
    (l : T + -q.fee ≤ U) (l' : T' + -q'.fee ≤ U')
    (e : x.ι = x'.ι)
    (b : (q.satin ()).word.ι = (q'.satin ()).word.ι) :
    (gift q g x l).tip = (gift q' g' x' l').tip := by
  rw [gift_tip,gift_tip,e,b]

end BSD.P4.Context.Covers
end

/-! ## Mantle -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open QSlot LegTwist
variable (g : h.Lock) (x : Wrd ↥s)

private lemma edge_mark (i j a : ↥s) (e : Cut h.solo.S)
    (p : (Gate.edge i j e).WF) (l : Cut h.solo.L) :
    h.solo.Forest true (legCut a l :: (Gate.edge i j e).cuts h.solo.dial) := by
  suffices m : ∀ (i j : ↥s) e, (Gate.edge i j e).WF → a ≠ i →
      h.solo.Forest true (legCut a l :: (Gate.edge i j e).cuts h.solo.dial) by
    by_cases t : a = i
    · rw [← Gate.cuts_rev]
      exact m j i _ p.rev (t.symm ▸ p.1)
    exact m i j e p t
  intro i j e w t
  exact ((P2.Rooted.edge w.1 ⟨e,Ctrl.Capped.of_edge w.2⟩).cons_mark
    (i := a) (.leg _ rfl) (by simp [t])).forest

private lemma reg_one (i : ↥s) (l : Cut h.solo.L) :
    Reg (g.book x) (legCut i l) := by
  have light := h.solo.b.bounded_finite
  have flex := h.solo.loose_bounded (.clear _) light
  rcases g with ⟨a,p⟩
  cases a with
  | glob => exact flex.reg_leg (h.validSolo x) i l
  | edge _ _ _ =>
    exact (flex.regular (h.validSolo x) (edge_mark _ _ _ _ p _)).head
  | arch j t =>
    let r := (atlas h.solo.P).cut false t
    change Reg (QSlot (h.solo.XG (.clear _) _) [pinCut j r]) (legCut i l)
    by_cases e : i = j
    · subst j
      have only : ∀ u, (r.val u).ArchOnly := by
        intro u z hz
        change t.val u * Pole.H z = 0
        rw [hz,mul_zero]
      have a := h.solo.unpinned_arch (.clear _) l r only (Leg.priced_bounded light _ _)
      have m := a.leg (h.validSolo x) i
      exact fun z => inferInstanceAs (Mono ((increase
        (QSlot (h.solo.XG (.clear _) (fun _ => x)) [pinCut i r]) (legCut i l)).app z))
    · exact (flex.regular (h.validSolo x)
        (((P2.Rooted.mark (i := j) (.pin r)).cons_mark (i := i) (.leg _ rfl)
          (by simp [e])).forest)).head

private def goodCuts : AddSubmonoid h.solo.T where
  carrier := {z | ∃ t : Cut h.solo.T, t.val = z ∧ Reg (g.book x) t}
  zero_mem' := ⟨0,rfl,reg_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl,u⟩ ⟨b,rfl,v⟩
    exact ⟨a+b,rfl,u.add v⟩

private lemma good_fee (q : Quilt h) (p : 0 ≤ q.fee) :
    q.fee ∈ goodCuts g x := by
  rw [Leg.Coat.fee, ← Finset.univ_sum_single q.legs,map_sum]
  refine sum_mem (fun i _ => ⟨_,?_,reg_one g x i ⟨q.legs i,p.2 i⟩⟩)
  refine LegTwist.ext rfl ?_
  funext j
  by_cases e : j = i <;> simp [e]

variable (q : Quilt h) (p : 0 ≤ q.fee)
abbrev bundle (D : ScaleD s) : Signal g x D (coated q x) D :=
  gift q g x (add_le_of_nonpos_right (neg_nonpos.mpr p))

lemma bundle_mono (D : ScaleD s) : Mono (bundle g x q p D).eval := by
  obtain ⟨a,t⟩ := gift_increase (T := h.seat D) q g x
    (add_le_of_nonpos_right (neg_nonpos.mpr p))
  let l : h.seat D ≤ h.seat D + q.fee := le_add_of_nonneg_right p
  have e := Licence.eq _ _ (Licence.eq_clear _ _ t (Licence.clear_climb l))
  rw [Licence.eval_climb, Licence.eval_comp] at e
  obtain ⟨_,eq,r⟩ := good_fee g x q p
  have := r.sections.mono_map (homOfLE l) (by rw [eq])
  exact mono_of_mono_fac e

lemma bundle_split {D} (A : Read g x D) : IsSplitMono (bundle g x q p D).eval := by
  let tray : h.solo.Tray := ⟨fun _ => coated q x, g.ps⟩
  have b : tray.Blank := ⟨(g.slot _).valid,(g.slot _).reg⟩
  have := bundle_mono g x q p D
  exact IsPMat.splitMono (X := g.book (coated q x)) b.pm ⟨_,⟨A.rep.iso.symm⟩⟩ _

private lemma tip_product_eq {a b c a' b' c'} {i j v w}
    (e : Tip.mk (s := s) a b i = .mk a' b' v)
    (f : Tip.mk (s := s) b c j = .mk b' c' w) :
    Tip.mk (s := s) a c (fun p r => j p r * i p r) =
      .mk a' c' (fun p r => w p r * v p r) := by
  cases e; cases f; rfl

variable {g x} {g' : h.Lock} {y x' y' : Wrd ↥s}
variable {D E D' E' : ScaleD s}

private lemma tip_comp_eq {z z' : Wrd ↥s} {A B C A' B' C' : h.solo.T}
    {a : Licence g x A y B} {b : Licence g y B z C}
    {a' : Licence g' x' A' y' B'} {b' : Licence g' y' B' z' C'}
    (e : a.tip = a'.tip) (f : b.tip = b'.tip) :
    (a.comp b).tip = (a'.comp b').tip :=
  (depict_comp ..).trans ((tip_product_eq e f).trans (depict_comp ..).symm)

/-- By rolling back the input letters and paying *only leg fee*, we
get a licence with prescribed tip ending at a leg increase. -/
private lemma sponsored (d : ℝ)
    (a : Signal g x D y E)
    {m} (rx : Quiver m x x') (ry : h.Climb y y') (Q : ScaleD s) :
    ∃ q : Quilt h, Thick d q ∧
      ∃ b : Licence g x' (h.seat (D+Q)) y' (h.seat (E+Q) + q.fee), b.tip = a.tip := by
  obtain ⟨q,w,r,s⟩ := Quiver.refund d rx g (h.seat (D+Q))
  have up : h.Above y E y' E := ⟨ry,le_rfl⟩
  let b := a.comp (up.op g)
  have t : h.seat (D+Q) + q.fee + b.fee ≤ h.seat (E+Q) + q.fee := by
    rw [map_add,map_add,add_right_comm _ q.fee,add_right_comm _ (h.seat Q)]
    exact add_le_add (add_le_add b.paid le_rfl) le_rfl
  exact ⟨q,w,r.comp (b.land t),(r.before _ s).trans (a.after _ (up.clear g))⟩

/-- A section map that tests like a licence of tip `t` against *incoming*
matches. And against vertices with licences that can bypass it. -/
private structure Test (d : ℝ) (t : Tip s)
    (f : g.sec x D ⟶ g.sec y E) : Prop where
  edge {U} (S : Scope h U) (short : narrow d S.test.band.slope)
      {g' : h.Lock} {x' y' D' E'} (c : S.Fits g' x' D' g x D) (c' : S.Fits g' y' E' g y E)
      (a : Signal g' x' D' y' E') (k : g'.key.Parallel g.key) (e : a.tip = t) :
    (Active.Filter h.solo U ()).map a.eval ≫ S.reading c' =
      S.reading c ≫ (Active.Filter h.solo U ()).map f
  vertex {z F} (a : Signal g z F x D) (b : Signal g z F y E)
      (ca : a.tip.Clear) (e : b.tip = t) :
    a.eval ≫ f = b.eval

private lemma test_of_sponsorship {d} (w : Thick d q)
    (r : Licence g x (h.seat D) y (h.seat E + q.fee)) (Y : Read g y E) :
    ∃ f : g.sec x D ⟶ g.sec y E, Test d r.tip f := by
  let tail := gift q g y (T := h.seat E + q.fee) (U := h.seat E)
    (by rw [add_assoc,add_neg_cancel,add_zero])
  let b : Signal g x D (coated q y) E := r.comp tail
  let v := bundle g y q w.1 E
  have : IsSplitMono v.eval := bundle_split g y q w.1 Y
  refine ⟨b.eval ≫ retraction v.eval, ?_, ?_⟩
  · intro U S short g' x' y' D' E' c c' a k e
    obtain ⟨p,t,m⟩ := w.2 _ short
    have new : S.Fits g' (coated p y') E' g (coated q y) E :=
      ⟨c'.word.mul m, c'.cuts⟩
    let u := bundle g' y' p t E'
    have same : u.tip = v.tip := gift_same _ _ _ _ _ _ _ _ c'.word.ι m.ι
    have same' : (a.comp u).tip = b.tip := tip_comp_eq e same
    rw [Functor.map_comp, ← Category.assoc, ← S.square c new (a.comp u) b k same',
      Licence.eval_comp, Functor.map_comp, Category.assoc _ _ (S.reading new),
      S.square c' new u v k same, Category.assoc, Category.assoc,
      ← Functor.map_comp,IsSplitMono.id,(Active.Filter h.solo U ()).map_id,Category.comp_id]
  · intro z F a c ca e
    have eq : (a.comp b).tip = (c.comp v).tip :=
      (a.before _ ca).trans (tip_comp_eq e.symm (show tail.tip = v.tip from rfl))
    rw [← Category.assoc, ← Licence.eval_comp, Licence.eq _ _ eq,
      Licence.eval_comp,Category.assoc,IsSplitMono.id,Category.comp_id]

structure Mantle (d : ℝ) (t : Tip s) (X : Read g x D) (Y : Read g y E)
    (f : X.out ⟶ Y.out) : Prop where
  edge {U} (S : Scope h U) (short : narrow d S.test.band.slope)
      {g' : h.Lock} {x' y' D' E'} (X' : Read g' x' D') (Y' : Read g' y' E')
      (c : S.Fits g' x' D' g x D) (c' : S.Fits g' y' E' g y E)
      (a : Signal g' x' D' y' E') (k : g'.key.Parallel g.key) (e : a.tip = t) :
    (C.R.gauge U 0).map (X'.map Y' a) ≫ S.call Y' Y c' =
      S.call X' X c ≫ (C.R.gauge U 0).map f
  vertex {z F} (Z : Read g z F) (a : Signal g z F x D) (b : Signal g z F y E)
      (ca : a.tip.Clear) (e : b.tip = t) :
    Z.map X a ≫ f = Z.map Y b

lemma mantle (d : ℝ) (a : Signal g x D y E)
    {m} (rx : Quiver m x x') (ry : h.Climb y y') (Q : ScaleD s)
    (X : Read g x' (D+Q)) (Y : Read g y' (E+Q)) :
    ∃ f, Mantle d a.tip X Y f := by
  obtain ⟨q,w,r,e⟩ := sponsored d a rx ry Q
  rw [← e]
  obtain ⟨f,test⟩ := test_of_sponsorship q w r Y
  refine ⟨X.note Y f,?_,?_⟩
  · intro U S small _ _ _ _ _ X' Y' c c' b k e
    exact Scope.between X'.rep X.rep Y'.rep Y.rep (Scope.point h U) b.eval f
      (w := S.reading c) (z := S.reading c') (test.edge S small c c' b k e)
  · intro _ _ Z a b ca e
    rw [Read.map,← Read.note_comp,test.vertex a b ca e]

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
