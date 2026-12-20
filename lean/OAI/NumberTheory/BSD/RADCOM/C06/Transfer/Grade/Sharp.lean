module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Setup
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Theory
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Induce
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
open Sheet Ob Arr Cut


section Repack

variable {C D : Sheet} (F : C.Map D) (ob : C.Ob → D.Ob) (arr : C.Arr → D.Arr)
  (ho : F.ob = ob) (ha : F.arr = arr)
include ho ha

/-- Definitional copy with explicit fields. -/
def repack : C.Map D :=
  { F with ob := ob, arr := arr
           src_arr := by subst ob arr; exact F.src_arr
           tgt_arr := by subst ob arr; exact F.tgt_arr
           arr_id' := by subst ob arr; exact F.arr_id'
           arr_add' := by subst ob arr; exact F.arr_add'
           arr_comp' := by subst ob arr; exact F.arr_comp' }

theorem repack_total [F.Total] : (repack F ob arr ho ha).Total := ⟨F.dom_all⟩

theorem repack_midExact [F.MidExact] : (repack F ob arr ho ha).MidExact := by
  subst ob arr
  change F.MidExact
  infer_instance

end Repack

namespace Setup
variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve} {s : Finset ℕ}
  (D : Setup W P E s) {A : HMat ℕ} {v : QRow ℕ}

/-! ## Walls; generic slots -/

section Generic

theorem mono ⦃A⦄ (h : (WallDom.rat s).Valid A) : (D.i A).Mono := (D.seq A h).mono

theorem epi ⦃A⦄ (h : (WallDom.rat s).Valid A) : (D.p A).Epi := (D.seq A h).epi

theorem wallR : D.R.IsRat s D.cR where
  laws := D.hp.wall.laws_epi D.epi (WallDom.rat_closed s)
    D.right.wall D.sharp.basic.wall.laws
  cover := D.hp.wall.cover D.epi (WallDom.rat_closed s)
    D.right.wall D.sharp.basic.wall.cover
  rk := D.right.rk

theorem triR : D.R.Triangle s :=
  D.hp.wall.triangle D.epi D.right.wall D.sharp.triangle

variable [WallTheory]

theorem wallL : D.L.IsRat s D.cL :=
  D.hi.wall.isStd_of_mono D.mono D.sharp.basic.wall D.left.wall (fun _ => D.left.rk)

theorem triL : D.L.Triangle s :=
  D.hi.wall.triangle_of_mono D.mono D.sharp.basic.wall D.wallL D.sharp.triangle

variable (h : (WallDom.rat s).Valid A) (pd : A.PosDefOn s)
include h pd

/-- Wall image length calculation after a scaled evaluation. -/
theorem wall_image {C : Sheet} (F : (W.R P).Map C) [F.Total] [F.MidExact]
    (q : C.Charge) (k : ℝ) (scale : ∀ X, q (F.ob X).full = X.rk * k)
    {p : Wall ℤ} (hp : (WallDom.rat s).Step p)
    (ha : p.t ≤ A.span s p.v) :
    q (F.arr (D.L.into p A)).im =
      q (F.ob (D.L.X A)).full * (1 - p.t / A.span s p.v) := by
  have h' := (WallDom.rat_closed s).back h hp
  have src : (D.L.into p A).src = D.L.X (A - p.wt) :=
    (D.left.wall.on h' hp).src
  have pos := pd.span_pos hp.ray.cols hp.ray.ne
  have nn := sub_nonneg.mpr ((div_le_one pos).mpr ha)
  rw [q.im, q.arr_mono (F.mono_arr (D.wallL.into_mono h hp) (by wt) (by wt)), F.src_arr, src,
    ← q.full, scale, scale, D.left.rk h, D.left.rk h',
    Wall.wt, pd.detP_restr_sub, max_eq_left nn]
  ring

theorem generic (hv : PacketRow s v) (B : Box) (w : ℝ) :
    (D.gen h B w).Induced (A.span s v)
      (D.L.cut A B w v) (D.M.cut A B w v) (D.R.cut A B w v) := by
  refine Row.induce _ ((D.sharp.basic.packet h pd hv).fan B w)
    (D.gr h hv B w) (Length.charge W.G) (.ofLen bot_le) ?_
  intro g t ht rt
  have step := hv.step 0 rt ht.1.le
  -- Compute at rational depth t. Choose the wall of width t.
  have len := D.wall_image h pd (W.gv P (.slot B w)) _ _
    (W.rk_gv _ : ∀ X, (Length.charge W.G) _ = _) step ht.2.le
  -- On the left, the wall image is disjoint from the complementary packet.
  have vert := (D.vert_into h step).map (W.gv P (.slot B w))
  have disj := vert.inf_left (D.gr h hv B w (other g) _)
    (D.sharp.basic.inf h pd hv rt ht.1.le ht.2.le B w (other g))
  rw [← (D.ker h hv B w g t).1] at disj
  -- The image therefore injects into the packet.
  refine len.ge.trans (Row.length_le_proj (D.proj h hv B w g t).1 ?_ disj _
    (.ofLen bot_le))
  exact (vert.lon.tgt ▸ im_le_full _ : _ ≤ _)

theorem inf (hv : PacketRow s v)
    {t : ℝ} (rt : RatReal t) (ht : 0 ≤ t) (ha : t ≤ A.span s v)
    (B : Box) (w : ℝ) (g : E.dyadic) :
    D.L.cut A B w v g (A.span s v - t) ⊓
      ((W.gv P (.slot B w)).arr (D.L.into ⟨v, 0, t⟩ A)).im = ⊥ ∧
    D.R.cut A B w v g (A.span s v - t) ⊓
      ((W.gv P (.slot B w)).arr (D.R.into ⟨v, 0, t⟩ A)).im = ⊥ := by
  have step := hv.step 0 rt ht
  exact (D.generic h pd hv B w).inf ((D.vert_into h step).map (W.gv P (.slot B w)))
    ht ha (D.sharp.basic.inf h pd hv rt ht ha B w g)
    (Length.charge W.G) (.ofLen bot_le)
    (D.wall_image h pd _ _ _ (W.rk_gv _) step ha)

variable (diag : A.Diagonal)
include diag

theorem axis {i : ℕ} (hi : i ∈ s) (B : Box) (w : ℝ) :
    (D.gen h B w).Induced (A.diagonal i)
      (D.L.axes A i B w) (D.M.axes A i B w) (D.R.axes A i B w) := by
  rw [← pd.span_unitRow (fun _ hj => diag hj) hi]
  exact D.generic h pd (.axis hi) B w

theorem fam (B : Box) (w : ℝ) :
    IsFanFam ⊥ (D.L.gS A B w).full s A.diagonal (fun i => D.L.axes A i B w) ∧
    IsFanFam ⊥ (D.R.gS A B w).full s A.diagonal (fun i => D.R.axes A i B w) :=
  Row.induce_fam (r := D.gen h B w)
    (D.sharp.basic.fam h pd diag B w) (fun _ hi => D.axis h pd diag hi B w)

theorem pair {i j : ℕ} {z : ℤ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hz : z = 1 ∨ z = -1)
    (B : Box) (w : ℝ) (g g' : E.dyadic) {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    D.L.cut A B w (QMat.unitRow i + z • QMat.unitRow j) (g + z • g') (b + b') ≤
      D.L.axes A i B w g b ⊔ D.L.axes A j B w g' b' ∧
    D.R.cut A B w (QMat.unitRow i + z • QMat.unitRow j) (g + z • g') (b + b') ≤
      D.R.axes A i B w g b ⊔ D.R.axes A j B w g' b' := by
  have f := D.sharp.basic.fam h pd diag B w
  have rhs := (D.axis h pd diag hj B w).gr_sup (f.fan hj)
    (D.gr h (.axis hi) B w g b)
    (f.stable hj hi hne.symm g b) g' b'
  exact (D.gr h (.pair hi hj hne hz) B w _ _).mono rhs
    (D.sharp.basic.pair h pd diag hi hj hne hz B w g g' hb hb')

end Generic

/-! ## Specialization -/

attribute [local instance] repack_total repack_midExact

section Local

/-- Local evaluation with the reduction on objects and arrows explicit. -/
abbrev eval (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P] (i : SlotV)
    (v : W.Place) (d : ℝ) :=
  repack (W.localV P i v d)
    (fun X => v.red d ((W.vertex P i).ob X))
    (fun f => v.redArr d ((W.vertex P i).arr f))
    (funext (W.ob_localV P i v d)) (funext (W.arr_localV P i v d))

/-- Reduction slot. -/
def loc (h : (WallDom.rat s).Valid A) (p : Nat.Primes) (d : ℝ)
    (B : Box) (w : ℝ) : Row W.C :=
  (D.row h).map (eval W P (.slot B w) (W.place p) d)

variable (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d)
include hd

theorem local_strict (X : W.C.Ob) :
    IsStrictOn ⊥ ((W.place p).red d X).full W.charge :=
  ((W.place p).tor_red hd X).strict.isStrictOn bot_le

theorem local_scale (i : SlotV) (X : (W.R P).Ob) :
    W.charge ((eval W P i (W.place p) d).ob X).full =
      X.rk * (i.scale * ((W.place p).weight * d)) := by
  change W.d ((W.place p).red d ((W.vertex P i).ob X)) = _
  rw [(W.place p).d_red hd (W.bundle_vertex _ _), W.r_vertex]
  ring

theorem local_len {Λ : Type*} [Infinite Λ]
    {X : W.C.Ob} (hx : W.Bundle X) {a : ℝ} {M : Λ → ℝ → W.G.Cut}
    (fan : IsFan ⊥ (W.η.ob X).full a M) (g : Λ) (b : ℝ) :
    W.charge ((W.place p).spec d X (M g b)) =
      W.charge ((W.place p).red d X).full * (1 - min (max b 0) a / a) := by
  rw [(W.extended p).charge_spec hd ⟨hx, fan.le_hi g b⟩]
  change _ * Length.charge W.G (M g b) = W.d _ * _
  rw [Row.packet_charge fan _ (.ofLen bot_le), (W.place p).d_red hd hx, ← mul_assoc]
  rfl

end Local

section Specialization
variable [WallTheory]
  (h : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (hv : PacketRow s v)
include h pd hv

theorem specialize {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
    (B : Box) (w : ℝ) :
    (D.loc h p d B w).Induced (A.span s v)
      (D.L.spec p d A B w v) (D.M.spec p d A B w v) (D.R.spec p d A B w v) := by
  have k := D.generic h pd hv B w
  have hl (g b) : W.Host (D.L.S A B w) (D.L.cut A B w v g b) :=
    ⟨bundle .., (k.gr g b).lle⟩
  have hm (g b) : W.Host (D.M.S A B w) (D.M.cut A B w v g b) :=
    ⟨bundle .., (k.gr g b).le⟩
  have hr (g b) : W.Host (D.R.S A B w) (D.R.cut A B w v g b) :=
    ⟨bundle .., (k.gr g b).rle⟩
  refine Row.induce_of_lengths _
    ((D.sharp.basic.packet h pd hv).spec_fan hp hd B w)
    ?_ ?_ (fun g b => (W.extended p).spec_le hd (hr g b))
    W.charge (local_strict p hd _) (local_strict p hd _) (local_strict p hd _)
    (local_len p hd (bundle D.L ..) k.left)
    (local_len p hd (bundle D.R ..) k.right)
  · intro g b
    rw [← map_le_iff_le_comap]
    · exact (W.extended p).map_spec hd (hl g b) (hm g b) (D.slot h B w).ion (k.gr g b).map_i
    · rw [Row.isrc]
      exact (W.extended p).spec_le hd (hl g b)
  · exact fun g b => (W.extended p).map_spec hd (hm g b) (hr g b)
      (D.slot h B w).pon (k.gr g b).right.le

theorem inf_spec
    {t : ℝ} (rt : RatReal t) (ht : 0 ≤ t) (ha : t ≤ A.span s v)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
    (B : Box) (w : ℝ) (g : E.dyadic) :
    D.L.spec p d A B w v g (A.span s v - t) ⊓
      ((eval W P (.slot B w) (W.place p) d).arr (D.L.into ⟨v, 0, t⟩ A)).im = ⊥ ∧
    D.R.spec p d A B w v g (A.span s v - t) ⊓
      ((eval W P (.slot B w) (W.place p) d).arr (D.R.into ⟨v, 0, t⟩ A)).im = ⊥ := by
  have step := hv.step 0 rt ht
  exact (D.specialize h pd hv hp hd B w).inf
    ((D.vert_into h step).map (eval W P (.slot B w) (W.place p) d))
    ht ha (D.sharp.basic.inf_spec h pd hv rt ht ha hp hd B w g)
    W.charge (local_strict p hd _)
    (D.wall_image h pd _ _ _ (local_scale p hd _) step ha)

end Specialization

section Crossing

variable (h : (WallDom.rat s).Valid A)

theorem vert_cross
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
    {B C : Box} (a : Box.Aligned p d B C) (w : ℝ) :
    (D.loc h p d B w).Vert (D.loc h p d C w)
      ((D.L.rf A).cross p d B C w)
      ((D.M.rf A).cross p d B C w)
      ((D.R.rf A).cross p d B C w) := by
  have weak (q : PacketRF W P E) : (q.rf A).WeakRF P :=
    (W.isRF (q.X A)).toWeakRF
  exact ⟨Table.cross_on .., Table.cross_on .., Table.cross_on ..,
    (weak D.L).cross_nat hp hd a.cross (weak D.M) (D.ihom h) w,
    (weak D.M).cross_nat hp hd a.cross (weak D.R) (D.phom h) w⟩

theorem vert_zone {p : Nat.Primes} {d : ℝ} (hd : 0 ≤ d)
    (B : Box) (w : ℝ) (S : Zone p) :
    (D.loc h p d B w).Vert (D.loc h p d B w)
      (W.project S (D.loc h p d B w).L)
      (W.project S (D.loc h p d B w).M)
      (W.project S (D.loc h p d B w).R) := by
  have l := (W.place p).local_red hd
  exact ⟨W.project_on .., W.project_on .., W.project_on ..,
    (W.project_natural S (l _) (l _) (D.loc h p d B w).ion).symm,
    (W.project_natural S (l _) (l _) (D.loc h p d B w).pon).symm⟩

theorem map_cross [WallTheory] (pd : A.PosDefOn s) (hv : PacketRow s v)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
    {B C : Box} {n : ℤ} (a : Box.Aligned p d B C)
    (t : C.band.translate (n * logPrime p) = B.band)
    {S : Zone p} {g g' : E.dyadic} (hs : S.Sends n g g')
    (w b : ℝ) :
    ((D.L.rf A).cross p d B C w ⊚ W.project S (D.loc h p d B w).L).map
      (D.L.spec p d A B w v g b) ≤ D.L.spec p d A C w v g' b ∧
    ((D.R.rf A).cross p d B C w ⊚ W.project S (D.loc h p d B w).R).map
      (D.R.spec p d A B w v g b) ≤ D.R.spec p d A C w v g' b :=
  ((D.vert_cross h hp hd a w).comp (D.vert_zone h hd B w S)).map_le
    ((D.specialize h pd hv hp hd B w).gr g b)
    ((D.specialize h pd hv hp hd C w).gr g' b)
    ((D.sharp.basic.packet h pd hv).map_cross hp hd a t hs w b)

end Crossing

/-! ## Assembly -/

variable [WallTheory]

public theorem sharpL : Sharp D.L D.πL s D.cL where
  correct := D.correctL
  triangle := D.triL
  basic :=
    { wall := D.wallL
      le := D.lle
      reg := D.regL
      packet := fun h pd hv =>
        { fan := fun B w => (D.generic h pd hv B w).left
          spec_fan := fun hp _ hd B w => (D.specialize h pd hv hp hd B w).left
          map_rad := fun _ _ _ _ _ _ => (D.map_rad h pd hv ..).1
          map_res := fun _ _ _ _ _ => (D.map_res h pd hv ..).1
          map_cross := fun hp hd a t _ _ _ hs w b => (D.map_cross h pd hv hp hd a t hs w b).1 }
      map_wall := fun h hp hv B w g b => (D.map_wall h hp hv B w g b).1
      inf := fun h pd hv rt ht ha B w g => (D.inf h pd hv rt ht ha B w g).1
      inf_spec := fun h pd hv rt ht ha _ _ hp hd B w g =>
        (D.inf_spec h pd hv rt ht ha hp hd B w g).1
      fam := fun h pd diag B w => (D.fam h pd diag B w).1
      pair := fun h pd diag hi hj he hz B w g g' _ _ hb hb' =>
        (D.pair h pd diag hi hj he hz B w g g' hb hb').1 }

public theorem sharpR : Sharp D.R D.πR s D.cR where
  correct := D.correctR
  triangle := D.triR
  basic :=
    { wall := D.wallR
      le := D.rle
      reg := D.regR
      packet := fun h pd hv =>
        { fan := fun B w => (D.generic h pd hv B w).right
          spec_fan := fun hp _ hd B w => (D.specialize h pd hv hp hd B w).right
          map_rad := fun _ _ _ _ _ _ => (D.map_rad h pd hv ..).2
          map_res := fun _ _ _ _ _ => (D.map_res h pd hv ..).2
          map_cross := fun hp hd a t _ _ _ hs w b => (D.map_cross h pd hv hp hd a t hs w b).2 }
      map_wall := fun h hp hv B w g b => (D.map_wall h hp hv B w g b).2
      inf := fun h pd hv rt ht ha B w g => (D.inf h pd hv rt ht ha B w g).2
      inf_spec := fun h pd hv rt ht ha _ _ hp hd B w g =>
        (D.inf_spec h pd hv rt ht ha hp hd B w g).2
      fam := fun h pd diag B w => (D.fam h pd diag B w).2
      pair := fun h pd diag hi hj he hz B w g g' _ _ hb hb' =>
        (D.pair h pd diag hi hj he hz B w g g' hb hb').2 }

end Setup
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
