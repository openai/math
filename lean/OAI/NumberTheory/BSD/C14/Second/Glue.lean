module

public import OAI.NumberTheory.BSD.C14.Second.Crossing
import OAI.NumberTheory.BSD.C14.Box.PointSpec
import OAI.NumberTheory.BSD.C14.Dual.RebatePoint
import OAI.NumberTheory.BSD.C14.Dual.Sat
public import OAI.NumberTheory.BSD.C13.Milestone
import OAI.NumberTheory.BSD.C13.Casting.Radial
public import OAI.NumberTheory.BSD.C14.Tape.Early
import OAI.NumberTheory.BSD.C14.Many.Packet
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Central.Point.TensorMaps
import OAI.NumberTheory.BSD.C14.Dual.BundleTensor
import OAI.NumberTheory.BSD.C04.RF.Strong
public import OAI.NumberTheory.BSD.C13.Change.Tab
import OAI.NumberTheory.BSD.C14.Dual.Strict

/-!
# Assemble hits from a placement

Discharge the hypotheses of Arena (tape test, desks, pairings)
and make the uniform choices for second-prime comparison. Before any
kernel calculation we have `Hit`: the .98 estimate is available for
any test that passes `Shadows`, the two-grid criterion. This criterion
now only involves horizontal markers — it does not mention the
vertical marker, nor the cuts being tested.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Second

/-! ## Desk construction -/

variable {A : AC} [A.Tensor] (P : A.Point)

/-- Insert a factor using an associativity isomorphism. -/
def insert (Y : A.Bundle) {X Z S : A.Bundle}
    (f : BoundedLatticeHom (Space P X) (Space P S))
    (g : BoundedLatticeHom (Space P Z) (Space P S))
    (e : P.obj ((Y ⊗ᵦ X) ⊗ᵦ Z) ≅ₒ P.obj (Y ⊗ᵦ S))
    (compat : ∀ y x z,
      e.dmap (P.dbox Y S y (f x ⊓ g z)) = P.dbox _ Z (P.dbox Y X y x) z) :
    Insert Y f g where
  lift := (e.dmapIso.symm : BoundedLatticeHom _ _).comp (P.dleft _ Z)
  box y x := by
    have h := compat y x ⊤
    rw [map_top, inf_top_eq] at h
    change e.dcomap (P.dbox _ Z _ ⊤) = _
    rw [← h, e.dcomap_dmap]
  scale U := by
    change len (e.dcomap (P.dleft _ Z U)) = _
    rw [e.len_dcomap, P.len_dleft]
  slice U z := by
    have h := compat ⊤ ⊤ (P.dspec Z z)
    rw [map_top, top_inf_eq, P.dbox_top] at h
    rw [← e.len_dmap]
    change len (e.dmapIso (e.dcomap (P.dbox _ Z U ⊤) ⊓ _)) = _
    rw [map_inf]
    change len (e.dmap _ ⊓ e.dmap _) = _
    rw [e.dmap_dcomap, h, ← P.dbox_inf, inf_top_eq, top_inf_eq, P.len_dbox_dspec_right]

def layout : Layout P where
  left := P.dleft
  right := P.dright
  box := P.dbox_eq_inf
  len_left_spec := P.len_dbox_dspec_left
  len_right_spec := P.len_dbox_dspec_right
  spec := P.dspec_tens
  tail Y X Z := insert P _ _ _ (P.mapIso (Y.assoc X Z)) fun y x z => by
    rw [P.dleft_apply, P.dright_apply, ← P.dbox_eq_inf]
    exact P.dbox_assoc ..
  mid Y Z X := insert P _ _ _
    ((P.mapIso (Y.assoc X Z)).trans
      (P.tensIsoMap (.refl _) (P.mapIso (X.braid Z)))) fun y x z => by
    rw [P.dleft_apply, P.dright_apply, inf_comm, ← P.dbox_eq_inf,
      Iso.trans_hom, Hom.comp_dmap, P.tensIsoMap_hom,
      P.dmap_tensHom_dbox_epi (Iso.surjective _) (Iso.surjective _),
      AC.Point.mapIso_hom, AC.Point.mapIso_hom, P.dbox_braid, Iso.refl_hom, Hom.id_dmap]
    exact P.dbox_assoc ..

def desk [A.Ntensor] (k : Layout P) (d : ℝ) (rebate : Rebate P d) : Desk P d where
  toLayout := k
  rebate := rebate
  cylClear h n := h.tens n.dclear_top
  cylFee Y _ _ h := ⟨Y.dgood_top.tens h, Y.fee_top_tens _ h⟩
  extend {N Y} X f B := by
    refine ⟨f ⊗ₕᵦ X.id, ?_, ?_⟩
    · rw [AC.Bundle.Hom.tens_fiber, AC.Bundle.id_fiber, Hom.dcomap_tens_id_tens_top]
    · rw [preimage, preimage, k.spec, P.dspec_top, P.map_tens, P.map_id,
        P.dcomap_tensHom_id_dbox_top, k.left_eq]
  cross X f hf := by
    refine ⟨P.tensHom f (P.obj X).id, P.tensHom_surjective hf (fun z => ⟨z,rfl⟩), ?_⟩
    intro a t
    exact P.dmap_tensHom_dbox_le ..

variable [A.Ambient] [AC.BarePlace.EvalGap]

theorem rebate {pr : Set Nat.Primes} (V : PlaceEnv A pr) (p : pr) {t} (ht : 0 < t) :
    Rebate ((V.place p).point t ht) t where
  pos := ht
  rule f _ hx _ hz := by
    refine ⟨hx.inf (hz.dcomap f), hz.sup (hx.dmap f), ?_⟩
    have h := (V.place p).point_rebate t ht f hx hz
    rw [V.wt_one, one_mul, AC.Point.dloss_fiber] at h
    exact h

theorem desks [A.Ntensor] {pr : Set Nat.Primes} (V : PlaceEnv A pr) : Rig.Desks V :=
  fun p _ ht => ⟨desk _ (layout _) _ (rebate V p ht)⟩

end OAI.NumberTheory.BSD.C14.Second

namespace OAI.NumberTheory.BSD.C14.Second.Rig

/-! ## A tape test at the origin packet -/

variable {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {rel : Relabel V}
  {D : Rig A pr} {C R : ℝ}
  [SlotAPI] [Loom.TapeResults]

theorem test (hl : Large (cushion C) R) (h : D.Valid V rel 1 C) (p : pr)
    (hrel : ∀ q : pr, ∃ (ι : Type) (_ : Fintype ι) (x : ι → A.BarePlace),
      (V.place q).Splits x ∧ ∀ i, rel q 1 (x i) 0 0) :
    ∃ N, TapeTest V p R D.R (D.origin R) N := by
  obtain ⟨r, hr⟩ := V.exists_ne p
  let X : Loom V p r := ⟨D.R⟩
  have ok : X.OK := ⟨h.full, hr.symm, h.rho_pos⟩
  have law := h.packet.one 0
  have cheap := (ok.cheap_pkt_iff law 0 target).mpr fun B => h.cheap B 0 0 target
  have good := ok.good_pkt law 0 target cheap hrel
  rw [Rat.cast_one, max_eq_left target_pos.le, div_one, min_eq_right target_lt.le] at good
  obtain ⟨N,u⟩ := good.smallReturn ok (score_pos hl.pos) (w_pos hl.pos)
  refine ⟨N,u.clear,?_,?_⟩
  · intro B b hf
    have recept := u.recv B (mul_pos (dOne_pos hl.pos) hf.pos) (hf.reception hl.one)
    rw [Loom.redImage, Loom.red, ok.read_pkt law] at recept
    exact recept
  · intro B b hf
    refine (u.bound B (hf.tape_width hl.one)).trans ?_
    rw [← ok.slot_rank B (w R), mul_comm 0.001001]
    exact mul_le_mul_of_nonneg_left (tape_ratio hl.pos) (D.Y R B).rank_nonneg

end OAI.NumberTheory.BSD.C14.Second.Rig

namespace OAI.NumberTheory.BSD.C14.Second

/-! ## The horizontal criterion and the comparison marker -/

open Mixed RankCircuits Filter

variable {X : Case} {S : ArithSys} (F : Bank X S) (i : Fin X.a) (c : ℚ)

@[expose] public section

def marker (j : ℕ) (b : ℚ) : Line S.A where
  obj := F.obj ((slot X i j).line c b)
  pkt _ := F.J _ (slot X i j).z.row

/-- The two cuts pass **every** test satisfying the two-grid criterion,
formed with a fresh horizontal marker, a set of sites, and relabeling. -/
def Hit (n : ℕ) (ρ : ℚ) (q : Nat.Primes)
    (T : (marker F i c 1 n).obj.DCut)
    (U : (marker F i c 2 (q.val * n : ℕ)).obj.DCut) : Prop :=
  ∃ (G : Finset Dyad) (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K)
    (s : G × Spot K (some q) → G),
    (∀ (g : G) (j : Spot K (some q)), j.Frob X.E 1 g (s (g,j))) ∧
    ∀ [AC.BarePlace.EvalGap] (ht : 0 < (ρ : ℝ) * logp q),
      let P := (S.place q).point _ ht
      let H := marker F i c 2 (q.val * n : ℕ)
      ∀ Z,
        Shadows P (marker F i c 3 n) (marker F i c 1 n) n H.obj G (fun j => s j)
          (pieceSpot S ht H ((q.val * n : ℕ) : ℝ)) Z →
        0.98 * len (T ⊗ᵈ U) ≤ len (P.dspec _ (T ⊗ᵈ U) ⊓ Z)

abbrev Eligible (p : Nat.Primes) (R : ℝ) (j n : ℕ) :
    (marker F i c j n).obj.DCut → Prop :=
  Comparing (S.place p) R n _ ((marker F i c j n).pkt 0 0 (1e-8 * (n : ℝ)))

def Offered (p : Nat.Primes) (R : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ρ : ℚ, 0 < ρ ∧ ρ < 0.0001 ∧
    ∀ᶠ q : Nat.Primes in cofinite, ∀ T U,
      Eligible F i c p R 1 n T → Eligible F i c p R 2 (q.val * n) U →
        Hit F i c n ρ q T U

end

variable {F i c} {C R : ℝ}
  {D : Rig S.A (goodPrimes X.E)}

def axis (j : ℕ) : Fin 1 ↪ ℕ := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim ..⟩

local notation "good" => S.goodEnv X.E

variable [C13.TabAPI]

/-! ## Discharge pairing for any horizontal marker -/

theorem pair (h : D.Strong F i (fun _ => c) 1 1 C)
    (j : ℕ) {b : ℚ} (hb : 0 < b) :
    Pair (good) D C (marker F i c j b) b := by
  have hn : (marker F i c j b).obj.Neutral :=
    F.neutral_turn i (axis j) (fun _ => c) hb
  have hr := F.rank_turn i (axis j) (fun _ => c) hb
  exact {
    neutral := hn
    rank := hr.symm ▸ pow_pos (Rat.cast_pos.mpr hb) _
    horiz := fun hp => ⟨F.tab_panel i (axis j) (fun _ => c) hb _ hp 0, rfl, rfl⟩
    cone := h.rules (axis j) hb
    cheap := h.single (axis j) hb rfl
    radial := fun p B _ _ hv l e =>
      ((marker F i c j b).game D).rad_cone h.toValid B p hv 0 l e
    pre := h.full.toPre.rten hn
  }

variable [SlotAPI] [SharpAPI]

/-! ## Uniform hits from the schedule -/

lemma hit (h : D.Strong F i (fun _ => c) 1 1 C)
    {p : goodPrimes X.E} {n : ℕ} {N : (D.R.tape (w R)).DCut} {B : Box} {ρ : ℚ}
    (hn : 0 < n)
    {G : Finset Dyad} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (mesh : Mesh X.E G K)
    (q : goodPrimes X.E)
    (sched : D.Scheduled (good) (S.relabel X.E) p C R (n : ℝ) N B ρ q)
    {T U} (ht : Eligible F i c p R 1 n T) (hu : Eligible F i c p R 2 (q.val.val * n) U) :
    Hit F i c n ρ q T U := by
  obtain ⟨s,hs⟩ := mesh.labels q q.prop
  refine ⟨G,K,‹_›,‹_›,s,hs,?_⟩
  intro _ ht' P H Z shadow
  have lo : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hi : (0 : ℚ) < (q.val.val * n : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos q.val.prop.pos hn)
  have step := crossed_spots h.toValid ht' R sched.cleared.cross hs H ((q.val.val * n : ℕ) : ℝ)
  rw [← Rat.cast_natCast n] at sched
  refine sched.compare ht'
    (by rw [Rat.cast_natCast,Rat.cast_natCast,Nat.cast_mul]) (desks _)
    (pair h 3 lo) (pair h 1 lo) (pair h 2 hi) ?_ ?_ mesh.size
    (s := fun j => s j) (leaf := pieceSpot S ht' H ((q.val.val * n : ℕ) : ℝ)) ?_ ?_
  · rw [Rat.cast_natCast]; exact ht
  · rw [Rat.cast_natCast]; exact hu
  · rw [Rat.cast_natCast]; exact step
  · rw [Rat.cast_natCast]; exact shadow

variable [Loom.TapeResults]

/-- From strong placements we get uniform hits. -/
public theorem offer (hC : 0 < C) (sup : C13.Supply F C) :
    ∃ R₀, ∀ R ≥ R₀, ∀ p, X.E.Good p → ∀ i c, Offered F i c p R := by
  obtain ⟨R₀, large⟩ := eventually_large (cushion_nonneg hC.le)
  refine ⟨R₀, ?_⟩
  rintro R hR p hp i c n hn
  obtain ⟨G,K,nf,gal,mesh⟩ := exists_mesh X.E
  obtain ⟨D,h⟩ := sup i 1 (fun _ => c) 1 1 Nat.zero_lt_one one_pos one_pos
  obtain ⟨N, t⟩ := Rig.test (large R hR) h.toValid ⟨p,hp⟩
    (fun q => ⟨Spot K (some q), inferInstance, _, S.splits K (some q), fun _ =>
      S.frobTest_spot Spot.Frob.zero⟩)
  obtain ⟨B,ρ,hρ,hρ',ev⟩ := Rig.schedule hC.le (large R hR) h.toValid t
    (show 0 < (n:ℝ) from Nat.cast_pos.mpr hn)
  refine ⟨ρ,hρ,hρ',?_⟩
  filter_upwards [ev, goodPrimes_cofinite X.E] with q sch hq
  intro T U ht hu
  exact hit h hn mesh ⟨q,hq⟩ sch ht hu

end OAI.NumberTheory.BSD.C14.Second
