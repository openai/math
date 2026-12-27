module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBandRank

/-!
# Sharp sectors

The sharp sector theorem supplies a tuned choice on our nominal pinned
venues. We identify all arithmetic operations on these bands with those
read from Shore, before analytic realizations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Log P3.Stars P4
variable {s : Setting} {S T : Venue s.k}
open SharedCat Time

namespace Venue

variable (S)

lemma Short.at_p {S : Venue s.k} (h : S.Short) : (S.prim 0).ShortAt s.p := by
  exact fun i hi => (h.wind i ((S.prim 0).mem_leaves.mp hi)).mono
    (show s.k.span ≤ s.k.l by linarith [s.k.margin])

/-- Clip focusing within the ball of radius r about x. -/
abbrev lens (x : ℝ → ℝ) (r : ℝ) : Venue s.k :=
  ⟨S.toAster.focus S.face x r, S.live, S.n⟩

lemma shrink_lens (x r) : S.Shrink (S.lens x r) :=
  ⟨rfl,rfl, fun i _ => S.toAster.wind_focus_le _ _ _ i, rfl⟩

lemma clip_lens (x r) :
    (S.prim 0).Clip ((S.lens x r).prim 0) (ball S.face x (r/4)) :=
  (S.prim 0).clip_focus _ _ _

/-- Short at p itself is enough. -/
abbrev Calm := (S.prim 0).ShortAt s.p

end Venue

end
end BSD.P5.Delta
end

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Log P3.Stars P4
variable {s : Setting} {S T : Venue s.k}

/-! ## The tuned choice -/

open Filter Topology

/-- Integral sector projection on a short venue, from good-band
sectors of the nominal primaries at cutoff zero. -/
public abbrev Venue.tones (h : S.Calm) : SectorProj S.face (S.pin 0) :=
  (S.valid_prim 0).bandPrism h (0 : ℤ) S.rim

namespace Setting

open Classical in
public def bell (s : Setting) : Chime s where
  cut S σ := if h : S.Calm then (S.tones h).cut σ else 0
  footprint S σ := by
    split
    · rename_i h
      exact fun _ _ => s.C.inBlock_mono S.valid.subset
        ((S.valid_prim 0).bandPrism_over h (0 : ℤ) S.rim σ _ _)
    · intro i j; exact (SWallet.ring s.B).zero_mem

public lemma bell_cut (h : S.Calm) (σ) :
    s.bell.cut S σ = (S.tones h).cut σ := dite_eq_left h

end Setting

@[expose] public section

/-- The actual deck of this setting. -/
abbrev Setting.seating (s : Setting) : s.SeatPlan := s.bell.deck

/-! ## Matching Shore -/

section
open Shore Wide

private theorem push_sq {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X Y Z : Band C}
    (x : X.CanPush F) (y : Y.CanPush F) (z : Z.CanPush F)
    (f : X.push F x ⟶ Y.push F y)
    (g : Y ⟶ Z) (h : X ⟶ Z) (e : f ≫ g.push F y z = h.push F x z)
    {a b c d : ℝ} (fa : f.Allows a c) (fb : f.Allows b d)
    (ga : g.Allows c c) (gb : g.Allows d d)
    (ha : h.Allows a c) (hb : h.Allows b d) :
    f.app fa fb ≫ F.map (g.app ga gb) = F.map (h.app ha hb) := by
  rw [← Band.Hom.push_app F y z, ← Band.Hom.push_app F x z,
    Band.Hom.app_app,Band.Hom.congr_app e]

/-- Interval formula with representative ending at a nonnegative cutoff. -/
private theorem after_climb {R : P2.Realization} {X Y : Shore R} {q : ℝ} (u : 0 ≤ q)
    {f : X ⟶ Y} {m : X.sea 0 ⟶ Y.sea q} (e : f.Rep m)
    {p : Nat.Primes} {a b c d : ℝ}
    (h : f.Allows p a c) (h' : f.Allows p b d) :
    (f.band p).app h h' ≫
      (rat R).map (((Y.inc u).localMap (.finite p)).app
        ((Y.toTide.fits u _).refl c) ((Y.toTide.fits u _).refl d)) =
      (rat R).map ((floorMap m p).app (h.atRep e) (h'.atRep e)) := by
  have t : f.band p ≫ Y.climb p u =
      (floorMap m p).push _ (X.can p 0) (Y.can p q) := by
    rw [e.band,Shore.read,readBand,slide_refl,Category.id_comp,Category.assoc,
      Y.slide_climb p (le_refl q) u,climb_refl,Category.comp_id]
  exact push_sq _ (X.can p 0) (Y.can p 0) (Y.can p q) (f.band p)
    ((Y.inc u).localMap (.finite p)) (floorMap m p)
    t h h' _ _ (h.atRep e) (h'.atRep e)

end

namespace Venue

open Shore

abbrev quay (S : Venue s.k) : Shore s.R := S.valid.shore s.Y

/-- Agreement with the interval read from a meromorphic morphism. -/
structure Sounds (f : S.quay ⟶ T.quay) (g : S.drum ⟶ T.drum) : Prop where
  lower : f.Allows s.p (0 : ℤ) (0 : ℤ)
  upper : f.Allows s.p S.rim T.rim
  eq : (f.band s.p).app lower upper = (Wallet.bill s.W).map g

theorem sound_bell (h : S.Calm) (σ) :
    Sounds (S.valid.cut s.Y σ) (s.report.map (s.bell.deck.cut S σ)) where
  lower := S.valid.allows_cut s.Y h _ _
  upper := S.valid.allows_cut s.Y h _ _
  eq := by
    rw [(S.valid.rep_prism s.Y σ 0).band_zero_app]
    change _ = (rat s.R).map (s.bell.cut S σ)
    rw [Setting.bell_cut h]; rfl

theorem sound_cut (h : S.Short) (σ) :
    Sounds (S.valid.cut s.Y σ) (s.report.map (s.bell.deck.cut S σ)) :=
  sound_bell h.at_p σ

theorem sound_coeff (S : Venue s.k) (i : s.J) :
    Sounds ((S.valid.coeff (show s.Y ⟶ s.Y from ⟨i⟩)).carry)
      (s.report.map (s.bell.deck.coeff i S)) where
  lower := ((S.valid.coeff _).dry 0).allows.mpr (S.coeff_allows i _)
  upper := ((S.valid.coeff _).dry 0).allows.mpr (S.coeff_allows i _)
  eq := ((S.valid.coeff _).rep 0).band_zero_app ..

lemma Turn.via (t : S.Turn T) : S.base.Via T.base :=
  ⟨t.base_le,le_rfl⟩

/-- The strike reads the Shore ferry. -/
theorem sound_strike (t : S.Strike T) :
    Sounds (S.valid.ferry T.valid t.turn.via s.Y) t.beat := by
  have r := S.valid.rep_ferry T.valid t.turn.via (A := s.Y) (.inl t.can)
  refine ⟨r.allows.mpr t.lower, r.allows.mpr t.upper, ?_⟩
  have := T.rise_iso t.nonneg
  have p := after_climb t.nonneg r (r.allows.mpr t.lower) (r.allows.mpr t.upper)
  have q := congrArg (Wallet.bill s.W).map t.beat_rise
  rw [Functor.map_comp] at q
  exact (cancel_mono ((Wallet.bill s.W).map ((Wallet.add s.W).map (T.rise t.nonneg)))).mp
    (p.trans q.symm)

end Venue

end

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
