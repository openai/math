module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Gapped
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpotCheck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SepRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound

/-!
# Removing the positive gap

We echo the window (repeat it, indexed by the natural numbers) without
changing the budget. Trim a thin band, thinner and thinner with the
echo index. Invertibility of the ticket on the trimmed leg is obtained
by relaxing the budget. Then the same holds for the original ticket,
still after relaxing, up to a low-rank error from the thin band; rank
completeness will finish the argument.

We codify this trim argument relative to an additive functor
simultaneously inverting the trimmed ticket and killing the thin band.
We build the two functors to which we apply it:
archimedean and integral echo (the latter for bounded budgets).
Reflection under echo then concludes the argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep LegTwist Filter

variable {C : Context} {W V : WX C} {g : Glass C.R}
variable {w : W.α → Wrd W.I} {i : W.I}
variable {D : Type*} [Category* D] [Preadditive D]

lemma GapKernel.iso {k x y : D} {p : x ⟶ y} (h : GapKernel k p) (hk : 𝟙 k = 0) :
    IsIso p := by
  obtain ⟨s,i,j,l,r⟩ := h
  rw [← Category.comp_id i,hk,Limits.comp_zero,Limits.zero_comp,zero_add] at r
  exact ⟨s,r,l⟩

structure Sieve (δ : W.α → ℝ) (F : W.vpG g ⥤ D) : Prop where
  loose : W.Loose g
  gap : ∀ {w}, W.Valid w →
    ∀ {A B : Band W.b}, Apart A.cut B.cut → Span (Real.log 2) A.cut B.cut →
      A.Gap B δ → ∀ {i d x y} {f : x ⟶ y}, W.BandTicket g w i A B d f → IsIso (F.map f)
  thin : ∀ {w}, W.Valid w → ∀ {K : Band W.b}, (∀ j, K.hi j - K.lo j ≤ δ j) →
    ∀ {i d x}, RepBy (W.shade g w i K d) x → 𝟙 (F.obj x) = 0

variable {F : W.vpG g ⥤ D} [F.Additive] {δ : W.α → ℝ}
    {A B : Band W.b}
    (hw : W.Valid w) (ha : Apart A.cut B.cut) (hs : Span (Real.log 2) A.cut B.cut)
include hw ha hs in
lemma Sieve.high (s : Sieve δ F) (hδ : ∀ j, 0 ≤ δ j) :
    ∀ᶠ d in W.rays.high,
      ∀ {x y} {f : x ⟶ y}, W.BandTicket g w i A B d f → IsIso (F.map f) := by
  obtain ⟨J,K,e,hg,tk,_⟩ := trim A B ha δ hδ
  have jl : J.cut ≤ A.cut := by rw [← e]; exact le_add_of_nonneg_right K.cut.property
  obtain ⟨π,hπ⟩ := ses_bands hw s.loose i e.symm
  have jm := (leg_blank hw s.loose i J.cut).pm
  have km := (leg_blank hw s.loose i K.cut).pm
  have sub (t : W.T) : Tendsto (fun d => d-t) W.rays.high W.rays.high := by
    simpa [sub_eq_add_neg] using W.rays.high_shift (-t)
  have vt : ∀ᶠ d in W.rays.high, ∃ y, ∃ t : RepBy (W.shade g w i J d) y,
      ∀ {x} (r : RepBy (W.shade g w i A d) x), IsIso (F.map (r.send t (π.app d))) := by
    filter_upwards [jm.repr_high, (sub (legCut i J.cut).val).eventually (km.repr_high.and km.conc_high)]
      with d rd hd
    obtain ⟨y,⟨t⟩⟩ := RepBy.exists_repBy rd
    obtain ⟨z,⟨u⟩⟩ := RepBy.exists_repBy hd.1
    obtain ⟨j,hj⟩ := hπ d hd.2
    exact ⟨y,t,fun r => ((gapKernel_send hj u r t).map F).iso (s.thin hw tk u)⟩
  let p : Cut W.T := legCut i B.cut
  filter_upwards [(sub p.val).eventually vt, vt] with d hx hy x y f k
  obtain ⟨x',r,hr⟩ := hx
  obtain ⟨y',t,ht⟩ := hy
  have := hr k.src
  have := ht k.tgt
  have sq : f ≫ k.tgt.send t (π.app d) =
      k.src.send r (π.app _) ≫ r.send t (inc _ p d) := by
    rw [← RepBy.send_comp, inc, ← π.naturality]
    exact (k.src.send_comp k.tgt t _ _).trans (congrArg (· ≫ _) k.rel.send) |>.symm

  rw [← isIso_comp_right_iff _ (F.map (k.tgt.send t (π.app d))),
    ← F.map_comp,sq,F.map_comp,isIso_comp_left_iff]
  exact s.gap hw (ha.mono jl le_rfl) (hs.mono jl le_rfl) hg ⟨r,t,r.rel_send ..⟩

/-- Echoes before relaxing. -/
abbrev repeatWX (W : WX C) := W.spreadOut (Prod.fst (β := ℕ))
abbrev repeatStep (W : WX C) : W.Step W.repeatWX := W.spreadOutStep Prod.fst

abbrev shrink (W : WX C) := mesh W.b.bump

include hw ha hs in
lemma sieve_echo {F : W.repeatWX.vpG g ⥤ D} [F.Additive]
    (s : Sieve W.shrink F) (l : W.Loose g) :
    ∀ᶠ d in W.rays.high,
      ∀ {x y} {f : x ⟶ y}, W.BandTicket g w i A B d f →
        IsIso (F.map ((VP.reindex Prod.fst).map f)) := by
  let r := W.repeatStep
  have ha' : Apart (r.band A).cut (r.band B).cut := fun j => ha (r.r j)
  have hs' : Span (Real.log 2) (r.band A).cut (r.band B).cut := fun j => hs (r.r j)
  filter_upwards [(W.spreadOut_high Prod.fst).eventually
    (s.high (i := r.e i) (r.valid hw) ha' hs' (fun _ => (mesh_pos _).le))]
    with d hd x y f k
  exact hd (BandTicket.step hw r l s.loose k)

/-- Echoes after relaxing. -/
abbrev far (W : WX C) := W.pull Prod.fst W.b.bump
abbrev farther (W : WX C) : W.repeatWX.Step W.far :=
  W.repeatWX.pullStep id _ (echo_le W.b)


end BSD.P4.WX

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep LegTwist Filter

variable {C : Context} {W : WX C}
variable {A B : Band W.repeatWX.b} {w : W.repeatWX.α → Wrd W.I} {i : W.I} {d : W.repeatWX.T}

abbrev soften (W : WX C) (g : Glass C.R) : W.repeatWX.vpG g ⥤ W.far.vpG g :=
  VP.relax W.b.le_bump

lemma farther_rat (hw : W.repeatWX.Valid w) (hg : A.Gap B W.shrink)
    {x y} {f : x ⟶ y} (k : W.repeatWX.BandTicket (.rat _) w i A B d f) :
    IsIso ((W.soften (.rat _)).map f) := by
  let s := W.farther
  exact (BandTicket.step hw s W.repeatWX.loose_rat W.far.loose_rat k).iso
    (gapped (s.valid hw) hg)

lemma farther_clear (l : W.repeatWX.Loose (.clear _)) (hw : W.repeatWX.Valid w)
    (ha : Apart A.cut B.cut) (hs : Span (Real.log 2) A.cut B.cut) (hg : A.Gap B W.shrink)
    {x y} {f : x ⟶ y} (k : W.repeatWX.BandTicket (.clear _) w i A B d f) :
    IsIso ((W.soften (.clear _)).map f) := by
  have hc := clean_short hw l ha hs k
  refine clean_reflect _ hc ?_
  have hv := farther_rat hw hg (k.trans ((W.repeatWX.legTray w i A.cut).pushSlot (.rat _)) rfl rfl)
  exact hv


variable {K : Band W.repeatWX.b} (hw : W.repeatWX.Valid w)
    (h : ∀ j, K.hi j - K.lo j ≤ W.shrink j)
include hw h

lemma thin_rat {x} (r : RepBy (W.repeatWX.shade (.rat _) w i K d) x) :
    W.b.error.Small (fun j => ENNReal.ofReal (C.R.rankAQ.raw (𝟙 (x.raw j)))) := by
  obtain ⟨z,hz,b⟩ := Catch.bound hw d i K.cut r
  refine (ErrorRate.decay_absorbs (r := W.b.radius) hz (charge_small K h)).of_le fun j => ?_
  rw [← ENNReal.ofReal_mul']
  · exact ENNReal.ofReal_le_ofReal (b j)
  · rw [Band.cut_apply, Leg.charge_band]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (K.le _))

lemma thin_clear {x} (r : RepBy (W.repeatWX.shade (.clear _) w i K d) x) :
    W.b.error.Small (fun j => ENNReal.ofReal (C.R.rankA.raw (𝟙 (x.raw j)))) := by
  have t := (W.repeatWX.legTray w i K.cut).pushSlot (.rat _)
  exact (thin_rat hw h ((r.change W.repeatWX.rationalize).pre (t.app d).symm)).of_le fun j =>
    ENNReal.ofReal_le_ofReal (C.R.rankAQ_id _).ge

end BSD.P4.WX

namespace BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory P3.Vol Log SharedCat
variable (R : Realization)

/-- Archimedean rank. -/
abbrev infRank : Rank (End R.W.arch) :=
  Ban.logRank _ R.W.finite R.W_dim

lemma infRank_id (x : Raw R.AQ) :
    R.infRank.raw (𝟙 ((Raw.baseChange R.W.archAQ).obj x)) = R.rankAQ.raw (𝟙 x) := by
  refine (Ban.evalMatRank_map (RingHom.id _) R.W.finite R.W.archAQ x.proj).trans ?_
  exact (Lat.evalMatRank R.W.actAQ x.proj).trans (Lat.rankOf_mat ..).symm

end BSD.P2.Realization

namespace BSD.P4.WX
open _root_.CategoryTheory CategoryTheory P2 P3.Vol SharedCat Log QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep LegTwist Filter

variable {C : Context} {W : WX C}

abbrev integralLimit (W : WX C) :=
  W.soften (.clear _) ⋙ C.R.rankA.Q W.b.error

abbrev archLimit (W : WX C) :=
  W.soften (.rat _) ⋙ W.far.archIgnore ⋙ C.R.infRank.Q W.b.error


private lemma q_zero {R : Type*} [Ring R] {L : Plot R} {α : Type} {b : Budget α}
    {S : α → Subring R} {r : Rank R} {ρ : ErrorRate α} {x : VP L b S}
    (h : r.Tiny ρ (𝟙 x)) : 𝟙 ((r.Q ρ).obj x) = 0 := by
  rw [← CategoryTheory.Functor.map_id, Rank.map_eq_zero_iff]
  exact h

lemma sieve_clear (l : W.repeatWX.Loose (.clear _)) :
    Sieve W.shrink W.integralLimit where
  loose := l
  gap := by
    intro w hw A B ha hs hg i d x y f k
    have := farther_clear l hw ha hs hg k
    exact (C.R.rankA.Q _).map_isIso _
  thin hw _ h _ _ _ r := q_zero (thin_clear hw h r)

lemma sieve_arch (W : WX C) : Sieve W.shrink W.archLimit where
  loose := W.repeatWX.loose_rat
  gap := by
    intro w hw A B _ _ hg i d x y f k
    have := farther_rat hw hg k
    exact (W.far.archIgnore ⋙ C.R.infRank.Q _).map_isIso _
  thin hw _ h _ _ _ r := q_zero ((thin_rat hw h r).of_le fun _ =>
    ENNReal.ofReal_le_ofReal (C.R.infRank_id _).le)

private lemma echo_iso {R : Type*} [Ring R] {L : Plot R} {α : Type} {b : Budget α}
    {S : α → Subring R} {r : Rank R}
    (h : Complete L r) (hc : ∀ i, r.Closed (S i))
    {x y : VP L b S} {f : x ⟶ y} (hf : IsIso ((r.echo b).map f)) : IsIso f := by
  have := (h.reflectsGInv hc b).reflectsIsomorphisms
  exact (isIso_iff_of_reflects_iso f _).mp hf


variable {w : W.α → Wrd W.I} {i : W.I} {A B : Band W.b}
    (hw : W.Valid w) (ha : Apart A.cut B.cut) (hs : Span (Real.log 2) A.cut B.cut)

include hw ha hs

lemma clear_short (b : W.b.Bounded) :
    BandUnit W (.clear _) w i A B := by
  have l := W.loose_bounded (.clear _) b
  have s := sieve_clear (W.repeatWX.loose_bounded _ (b.comp Prod.fst))
  apply unit_high (leg_blank hw l _ _).pm
  filter_upwards [sieve_echo (i := i) hw ha hs s l] with d hd x y f k
  exact echo_iso C.R.complete_plot (fun _ => C.R.palette_closed _) (hd k)

lemma rat_short :
    BandUnit W (.rat _) w i A B := by
  apply unit_high (leg_blank hw W.loose_rat _ _).pm
  filter_upwards [sieve_echo (i := i) hw ha hs W.sieve_arch W.loose_rat] with d hd x y f k
  apply locally_reflect
  · exact echo_iso (S := fun _ => ⊤) (Ban.complete _ C.R.W.finite C.R.W_dim)
      (fun _ _ _ _ _ => trivial) (hd k)
  intro α r b
  let s := W.spreadOutStep r
  exact (BandTicket.step hw s W.loose_rat (W.spreadOut r).loose_rat k).iso <|
    rat_of_clear (s.valid hw) (clear_short (s.valid hw)
      (fun j => ha (r j)) (fun j => hs (r j)) b)

omit ha hs


lemma sep_clear_impl (hb : W.b.Bounded) (i : W.I) (p q : Cut W.L)
    (h : Apart p q) (hs : Span (Real.log 2) p q) :
    UnitCut (W.legSlot (.clear _) w i p) (legCut i q) :=
  unit_of_band hw (W.loose_bounded _ hb) hb.light _ _ fun _ _ ha hb' =>
    clear_short hw (h.mono ha hb') (hs.mono ha hb') hb

lemma sep_rat_impl (hb : W.b.Light) (i : W.I) (p q : Cut W.L) (h : Apart p q) :
    UnitCut (W.legSlot (.rat _) w i p) (legCut i q) :=
  unit_of_band hw W.loose_rat hb _ _ fun _ _ ha hb =>
    rat_of_short hw (fun ha hs => rat_short hw ha hs) (h.mono ha hb)

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
