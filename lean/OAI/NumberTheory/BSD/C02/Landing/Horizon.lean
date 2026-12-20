module

public import OAI.NumberTheory.BSD.C02.Landing.Touchdown
public import OAI.NumberTheory.BSD.C02.Landing.Altitude
import OAI.NumberTheory.BSD.C02.Fence.OfCode
import OAI.NumberTheory.HeckeWeil.G.Height

/-!
# From one place to the generic geometry

Given a synchronization result, call a generic point *tracked* by
a path at measured v if the path heads towards the point's
specialization direction. Transfer laws back from that one
v to the generic web via the isometric embedding. (And of course
read any specifically local requirements at every requested v.)

For example, the literal rank recovery formula. The path joining the
graph ray and the domain ray tracks the generic join of their points;
thus its length slope identifies the generic join rank.

With this we can complete all the landing requirements on the same stage.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open HeckeWeil AR G Sync Filter Topology

variable {B : Bench} {M : Mesh B.wt} {T : Frame} [Copies T] {A A' : T}
  {D : Persona M T} {E : Result D} {v : B.V}

def Tracks (x : E.X A) (f : ℝ → E.Y v A) : Prop :=
  Heads f (E.dir v x)

namespace Tracks

variable {x y : E.X A} {f g : ℝ → E.Y v A}

theorem zero (E : Result D) (v : B.V) (A) :
    Tracks (0 : E.X A) (fun _ => (0 : E.Y v A)) := by
  rw [Tracks, Emb.zero]
  exact heads_const _

theorem self (v : B.V) (x : E.X A) :
    Tracks x (fun t => E.beam.R v (dil t x)) := by
  simp_rw [← E.dir_apply]
  exact Tits.heads _

theorem named (E : Result D) (v : B.V) (x : D.Family A) :
    Tracks (E.name x) (see E v x) := self v _

theorem congr (hx : Tracks x f) (h : ∀ t, 0 < t → f t = g t) :
    Tracks x g :=
  Heads.congr' hx ((eventually_gt_atTop _).mono h)

theorem axis (E : Result D) (v : B.V) (A) (s : ℝ) :
    Tracks (anchor s : E.X A) (fun t => (anchor (s*t) : E.Y v A)) := by
  rw [Tracks, (E.dir_law v).anchor]
  apply (Tits.heads _).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (Sky.anchor_apply s ht).trans (by rw [mul_comm])

theorem axis1 (E : Result D) (v : B.V) (A) :
    Tracks (anchor 1 : E.X A) (fun t => (anchor t : E.Y v A)) := by
  simpa only [one_mul] using axis E v A 1

theorem act (hx : Tracks x f) (p : A ⟶ᵍ A') :
    Tracks (p ▷ᵍ x) (fun t => p ▷ᵍ f t) := by
  rw [Tracks, Emb.act]
  exact Heads.gact hx p

theorem ten (hx : Tracks x f) {y : E.X A'} {g : ℝ → E.Y v A'} (hy : Tracks y g) :
    Tracks (x ⊗ᵍ y) (fun t => f t ⊗ᵍ g t) := by
  rw [Tracks, Emb.ten]
  exact Heads.gten hx hy

theorem stack (I : Slots) {x : I → E.X A} {f : I → ℝ → E.Y v A}
    (hx : ∀ i, Tracks (x i) (f i)) :
    Tracks (stack I x) (fun t => stack I (fun i => f i t)) := by
  rw [Tracks, Result.dir_stack]
  exact Sky.heads_stack I hx

theorem pair (hx : Tracks x f) (hy : Tracks y g) :
    Tracks (x ⊕ᵍ y) (fun t => f t ⊕ᵍ g t) := by
  refine (stack .two (f := Bool.rec f g) ?_).congr (fun t _ => ?_)
  · rintro (_|_)
    · exact hx
    · exact hy
  rw [pairStack]
  congr 1
  funext i; cases i <;> rfl

theorem mix {I : Slots} {x : E.X (T.copy I ▣ A)} {f : ℝ → E.Y v (T.copy I ▣ A)}
    (hx : Tracks x f) (p : I.GLQ) :
    Tracks (mix I p x) (fun t => mix I p (f t)) := by
  rw [Tracks, Result.dir_mix]
  exact Heads.gmix I hx p

theorem shear (hx : Tracks x f) (hy : Tracks y g) :
    Tracks (shear x y) (fun t => shear (f t) (g t)) :=
  (hx.pair hy).mix _

theorem sup (hx : Tracks x f) (hy : Tracks y g) :
    Tracks (x ⊔ y) (fun t => f t ⊔ g t) := by
  rw [Tracks, (E.dir_law v).sup]
  exact Heads.sup hx hy

theorem eq (hx : Tracks x f) (hy : Tracks y g)
    (h : ∀ t, 0 < t → f t = g t) : x = y :=
  ((E.dir v).eq_iff _ _).mp (Heads.unique (hx.congr h) hy)

theorem le (hx : Tracks x f) (hy : Tracks y g)
    (h : ∀ t, 0 < t → f t ≤ g t) : x ≤ y :=
  sup_eq_right.mp ((hx.sup hy).eq hy fun t ht => sup_eq_right.mpr (h t ht))

theorem tendsto_len (hx : Tracks x f) :
    Tendsto (fun t => len (f t) / t) atTop (𝓝 (len x)) := by
  rw [← (E.dir_law v).len x]
  exact Heads.len hx

theorem tendsto_dist (hx : Tracks x f) (hy : Tracks y g) :
    Tendsto (fun t => dist (f t) (g t) / t) atTop (𝓝 (dist x y)) := by
  rw [← (E.dir v).dist x y]
  exact Heads.dist hx hy

theorem sup' (J : Slot) {x : J → E.X A} {f : J → ℝ → E.Y v A}
    (h : ∀ j, Tracks (x j) (f j)) {S : Finset J} (hS : S.Nonempty) :
    Tracks (S.sup' hS x) (fun t => S.sup' hS (fun j => f j t)) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton => simpa using h _
  | cons j S _ hS ih =>
    simp only [Finset.sup'_cons hS]
    exact (h j).sup ih

end Tracks

/-! ## Separation -/

section
open BSD.Sep

theorem Tracks.tendsto_disp {L : Slot} {x : E.X (T.copy L.slots ▣ A)}
    {f : ℝ → E.Y v (T.copy L.slots ▣ A)} (hx : Tracks x f) (g : Gate L) :
    Tendsto (fun t => g.mDisp (f t) / t) atTop (𝓝 (g.mDisp x)) := by
  have hr : Tracks (g.mReps x) (fun t => g.mReps (f t)) :=
    (Tracks.stack _ fun _ => hx).act _
  exact hr.tendsto_dist (hr.mix _)

theorem Tracks.pieces {s : Schedule} {e : s.Leg} {x : E.X (T.copy e.D.slots ▣ A)}
    {f : ℝ → E.Y v (T.copy e.D.slots ▣ A)} (hx : Tracks x f)
    (h : ∀ t, 0 < t → Pieces e t (f t)) :
    MPieces s e.req x where
  lower := (Tracks.axis ..).le hx fun t ht => (h t ht).1
  upper := hx.le (Tracks.axis ..) fun t ht => (h t ht).2.1
  swap := ge_of_tendsto (hx.tendsto_disp _)
    ((eventually_gt_atTop 0).mono fun t ht => (le_div_iff₀ ht).mpr (h t ht).2.2.1)
  gate i := le_of_tendsto (hx.tendsto_disp _)
    ((eventually_gt_atTop 0).mono fun t ht => (div_le_iff₀ ht).mpr ((h t ht).2.2.2 i))

private theorem free_sup {P : Type} {ν : P → ℝ} (S : Stage ν) {A} (J : Slot)
    (x : J → S.X A) (h : ∀ j, S.h (x j) ≤ 0) {s : Finset J} (hs : s.Nonempty) :
    S.h (s.sup' hs x) ≤ 0 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simpa using h _
  | cons j s _ hs ih =>
    rw [Finset.sup'_cons hs]
    exact (le_add_of_nonneg_left (S.h_nonneg _)).trans ((S.h_submod ..).trans
      (add_nonpos (h j) ih))

theorem separates (E : Result D) [Windows E.X] {s : Schedule} (h : D.Separates s) :
    MSeparates s (landed E) := by
  have : Windows (landed E).X := inferInstanceAs (Windows E.X)
  apply MSeparates.of_codes
  intro c hc
  obtain ⟨A,J,x,q,k⟩ := local_pieces E h ⟨c,hc⟩
  let v : B.V := Classical.ofNonempty
  exact ⟨A,_, free_sup (landed E) J _ (fun j => ticket E (q j)) Finset.univ_nonempty,
    (Tracks.sup' J (fun j => Tracks.named E v (x j)) Finset.univ_nonempty).pieces (k v)⟩

end

/-! ## Graphs -/

namespace Tracks
variable {x : E.X A} {f : ℝ → E.Y v A}

theorem shape (hx : Tracks x f) {p : ℝ}
    (h : ∀ t, 0 < t → Single.Shape t p (f t)) :
    IsInd x ∧ len x = p := by
  have l : len x = p :=
    tendsto_nhds_unique_of_eventuallyEq hx.tendsto_len tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun t ht => by
        dsimp
        rw [(h t ht).2.2.1, mul_div_cancel_right₀ _ ht.ne'])
  refine ⟨⟨(zero ..).le hx (fun t ht => (h t ht).1),
    hx.le (axis1 ..) (fun t ht => (h t ht).2.1), ?_⟩, l⟩
  rw [l,size,dist_comm]
  refine tendsto_nhds_unique_of_eventuallyEq (((zero ..).tendsto_dist hx).pow 2)
    tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [div_pow,(h t ht).2.2.2,mul_div_cancel_right₀ _ (pow_pos ht _).ne']

theorem arc (hx : Tracks x f) {p q : ℝ}
    (h : ∀ t, 0 < t → 2 * len (f t) - t ∈ Set.Icc (t * p - q) (t * p)) :
    2 * len x - 1 = p := by
  have l := (hx.tendsto_len.const_mul 2).sub_const 1
  apply le_antisymm (le_of_tendsto l ?_)
  · have m : Tendsto (fun t => p - q/t) atTop (𝓝 p) := by
      simpa using (tendsto_const_nhds (x := p)).sub (tendsto_const_nhds.div_atTop (a := q) tendsto_id)
    refine le_of_tendsto_of_tendsto m l ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
    simpa only [mul_comm] using (h t ht).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
    simpa only [mul_comm] using (h t ht).2

end Tracks

namespace Fleet
open Graphs

private theorem disjoint {W : Web T} [Lat W] [Blocks W] [Conic W] [AllTight W]
    {x : W (pairReg A)} (hx : IsInd x ∧ len x = 1/2)
    (h : x ⊔ (0 ⊕ᵍ anchor 1) = anchor 1) :
    x ⊓ (0 ⊕ᵍ anchor 1) = 0 := by
  symm
  refine eq_of_len_eq (le_inf hx.1.1 ?_) ?_
  · have hl : (0 : W A) ⊕ᵍ 0 = 0 := by rw [pairStack_self, Web.ten_zero]
    exact hl.symm.trans_le ((pairStack_le_iff ..).mpr ⟨le_rfl, anchor_nonneg zero_le_one⟩)
  · have g := ValLat.len_val x (0 ⊕ᵍ anchor 1)
    rw [h, hx.2, len_pairStack, len_zero, len_anchor, Lat.rate_one,
      len_anchor, Lat.rate_one] at g
    rw [len_zero]
    linarith

variable (E)
variable {d : Dial B} (a : Fleet D d)

private theorem depth {m : Sq B.F 0} {v : B.F.Pl} {t : ℝ}
    (hv : v ∈ B.S) (ht : 0 < t) (hm : m.Deeper v t) :
    (landed E).R v (dil (d.σ*t) (E.name (a.graph m))) =
      (landed E).R v (dil (d.σ*t) (anchor 1 ⊕ᵍ 0)) := by
  have hs := (mul_pos d.pos ht).le
  rw [dil_pairStack, dil_anchor hs, mul_one, dil_zero, Bare.R_pairStack,
    Bare.R_anchor, Bare.R_zero]
  change (terminal E v).R _ = anchor _ ⊕ᵍ 0
  rw [here E ⟨v,hv⟩]
  exact (a.local_formation E ⟨v,hv⟩ hs).depth ht hm (one_mul _).symm

include a in
theorem graph_data : Nonempty (GraphData B.F B.S (landed E) d.σ) := by
  let v : B.V := Classical.ofNonempty
  have form t (ht : 0 < t) := a.local_formation E v ht.le
  have g {j} (m : Sq B.F j) := Tracks.named E v (a.graph m)
  have f {j} (m n : Sq B.F j) := Tracks.named E v (a.fork m n)
  have i {j} (m : Sq B.F j) := (g m).shape fun t ht => (form t ht).graph m
  have k {j} (m n : Sq B.F j) := (f m n).shape fun t ht => (form t ht).fork m n
  have z := Tracks.zero E v
  have u := Tracks.axis1 E v
  refine ⟨{
    U := d.U
    large := d.U_le
    r := a.r
    graph m := E.name (a.graph m)
    fork m n := E.name (a.fork m n)
    graph_ind m := (i m).1
    graph_len m := (i m).2
    graph_h h := ticket E (a.graph_quote h)
    graph_inf m := disjoint (i m) (((g m).sup ((z _).pair (u _))).eq (u _)
      (fun t ht => (form t ht).target m))
    rank m := ?_
    cylinder h := (g _).eq (((g _).ten (z _)).act _) fun t ht => (form t ht).cylinder h
    swap h := (g _).eq (((u _).shear (z _)).act _) fun t ht => (form t ht).swap h
    depth := a.depth E
    fork_ind m n := (k m n).1
    fork_len m n := (k m n).2
    fork_h hm hn := ticket E (a.fork_quote hm hn)
    fork_graph m n := (f m n).le ((g m).pair (g n)) fun t ht => (form t ht).thin m n
    fork_diag m n := ((f m n).act _).le (((u _).shear (z _)).pair (u _))
      fun t ht => (form t ht).diag m n
    fork_mul h := ((f ..).act _).le ((u _).pair (g _)) fun t ht => (form t ht).mul h
    fork_add h := ((f ..).mix _).le ((u _).pair (g _)) fun t ht => (form t ht).add h
  }⟩
  have t := d.tends_frac m
  rw [← ((g m).sup ((u _).pair (z _))).arc (fun t ht => (form t ht).source m)] at t
  exact t

end Fleet

/-! ## Raw models -/

open Ent

namespace Tracks

theorem cmp {x y : E.X A} {f g : ℝ → E.Y v A}
    {x' y' : E.X A'} {f' g' : ℝ → E.Y v A'} {c : ℝ}
    (hx : Tracks x f) (hy : Tracks y g) (hx' : Tracks x' f') (hy' : Tracks y' g')
    (h : ∀ t, 0 < t → dist (f t) (g t) ≤ c * dist (f' t) (g' t)) :
    dist x y ≤ c * dist x' y' := by
  refine le_of_tendsto_of_tendsto (hx.tendsto_dist hy) ((hx'.tendsto_dist hy').const_mul _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h t ht) ht.le

end Tracks

variable (E)
variable {d : B.F.Pl → Diorama B.size.ent} {goals : Set (Set (Request d))}

namespace Manifest

variable (a : Manifest D goals)

def line : Temps a.r E.X := fun A t => dil t (E.name (a.anc A))

theorem generic : IsTemps (a.line E) (Set.Ici 0) := by
  let v : B.V := Classical.ofNonempty
  have l := a.local_temps E v
  have t A {s : ℝ} (hs : 0 ≤ s) :
      Tracks (a.line E A s) (fun u => see E v (a.anc A) (u*s)) :=
    (Tracks.self v _).congr fun u hu => congrArg _ (dil_dil hu.le hs _)
  have nn {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) := mul_nonneg hu.le hs
  refine {
    zero _ := dil_zero_left _
    center A _ hs := (E.bare.center_R v _).mp (l.center A hs)
    speed A s p hs hp := ?_
    act g _ hs := ((t _ hs).act _).eq (t _ hs) fun _ h => l.act g (nn h hs)
    ten _ _ _ hs := (((t _ hs).ten (t _ hs)).act _).eq (t _ hs) fun _ h => l.ten _ _ (nn h hs)
    control f _ _ hs hp hps :=
      ((((t _ hs).ten (t _ hp)).act _).act _).eq (((t _ hs).ten (t _ hp)).act _) fun _ h =>
        l.control f (nn h hs) (nn h hp) (mul_le_mul_of_nonneg_left hps h.le)
    ea x f p _ hs := ?_
  }
  · refine tendsto_nhds_unique_of_eventuallyEq ((t A hs).tendsto_dist (t A hp))
      tendsto_const_nhds ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [l.speed A (nn hu hs) (nn hu hp), ← mul_sub, abs_mul, abs_of_pos hu,
      mul_assoc, mul_div_cancel_left₀ _ hu.ne']
  · have tx := Tracks.self v x
    exact ((tx.ten (t _ hs)).act _).cmp (((tx.ten (t _ hs)).act _).act _)
      ((tx.ten (t _ hs)).act _) (((tx.ten (t _ hs)).act _).act _)
      fun _ h => l.ea _ f p (nn h hs)

@[implicit_reducible] def climate : Climate B.size.ent (landed E) (Set.Ici 0) where
  r := a.r
  line := a.line E
  isTemps := a.generic E
  loc_isTemps v := by
    change IsTemps (r := a.r) (fun A t => (terminal E v).R (a.line E A t)) _
    by_cases hv : v ∈ B.S
    · rw [here E ⟨v,hv⟩]
      exact a.local_temps E ⟨v,hv⟩
    · rw [away E hv]
      exact a.generic E
  free A _ ht := free E (a.ticket A) ht

theorem pictures (v : B.F.Pl) :
    ∃ p : Single.Picture a.r (terminal E v).Y (d v), ∀ hv : v ∈ B.S,
      Single.Accurate 1 (fun A t => (terminal E v).R (a.line E A t)) p ∧
      ∀ (q : Request d) (x : D.Family (a.r q.lab)),
        Single.Answer 1 q v (a.exhibit E ⟨v,hv⟩) (see E ⟨v,hv⟩ x) →
          Single.Answer 1 q v p (fun t => (terminal E v).R (dil t (E.name x))) := by
  by_cases hv : v ∈ B.S
  · rw [here E ⟨v,hv⟩]
    exact ⟨_, fun _ => ⟨a.accurate_exhibit E ⟨v,hv⟩, fun _ _ => id⟩⟩
  · exact ⟨fun _ _ => 0, fun h => False.elim (hv h)⟩

include a in
theorem raw : Raw goals B.S (landed E) := by
  choose p h using a.pictures E
  refine ⟨a.climate E, p, fun v hv => ?_, fun g hg => ?_⟩
  · have b := (h v hv).1
    exact {
      center := b.center
      dist_sq x y := by simpa only [one_pow, one_mul] using b.dist_sq x y
      anchor := b.anchor
      shear := b.shear
    }
  · obtain ⟨q,hq,x,hx,l⟩ := a.solves_exhibit E ⟨g,hg⟩
    have ans v hv := (h v hv).2 q x (l ⟨v,hv⟩)
    let v : B.V := Classical.ofNonempty
    refine ⟨q,hq,E.name x,{
      center := ?_
      price := Landing.ticket E hx
      size_sq := ?_
      lower v hv _ ht := (ans v hv).lower ht
      emits v hv _ ht := (ans v hv).emits ht
    }⟩
    · have c := (l v).center zero_lt_one
      rw [see,dil_one] at c
      exact (E.bare.center_R v _).mp c
    · have g := (l v).size_sq zero_lt_one
      rw [see,dil_one,(E.beam.solar v).size,one_pow,one_mul,one_mul] at g
      exact g

end Manifest

public theorem runway [SyncAPI] {s : Sep.Schedule} (h : Ready D goals s) :
    ∃ S : Stage B.F.wt, Windowed S.toBare ∧ MSeparates s S ∧
      HasGraphs B.F B.S S ∧ Raw goals B.S S := by
  let := h.windows
  obtain ⟨R,hg,hl⟩ := SyncAPI.synchronize D h.valid
  obtain ⟨a⟩ := h.manifest
  refine ⟨_, windowed R hg hl, separates R h.separates, fun σ hσ => ?_, a.raw R⟩
  obtain ⟨δ,rfl⟩ := exists_dial B hσ
  exact (h.fleet δ).some.graph_data R

end OAI.NumberTheory.BSD.C02.Landing
