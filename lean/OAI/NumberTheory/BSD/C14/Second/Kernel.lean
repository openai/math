module

public import OAI.NumberTheory.BSD.C14.Second.Spec
public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C14.Tape.Early
import OAI.NumberTheory.BSD.C14.Second.Glue
public import OAI.NumberTheory.BSD.C15.Pencil.Divisibility
public import OAI.NumberTheory.BSD.C15.PK.Chain
import OAI.NumberTheory.BSD.C15.Pencil.Tensor
import OAI.NumberTheory.BSD.C15.Pencil.Rect
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C14.Second.Bracket
import OAI.NumberTheory.BSD.C14.Box.PointSpec

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Second

open HeckeWeil.AR ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen
open C15.PK Mixed

variable {X : Case} {S : ArithSys} (F : Bank X S) {P : S.A.Point} {q : Nat.Primes}

/-! ## Kernel cylinders -/

def kernel (P : S.A.Point) (s : Shape) (a : Width) (f : MarkVal) (r : ℚ) :=
  (F.powHom P (s.dec (r • a)) s f r).dker

section
variable {F} [TestAPI] {s t d : Shape} {a : Width} {f : MarkVal} {r : ℚ}
  (hp : PlaceOK S P (some q))
include hp

theorem kill_iff (hs : s.Valid) (hf : (sectionsPK X.E s.z (some q)).Sec a f)
    (hr : 0 < r) {U} :
    (F.test P (some q) s U).Kill a f r ↔ U ≤ kernel F P s a f r :=
  F.kill_iff hp (hf.step hs _) hf hr

theorem kill_span {ι : Type} (hs : s.Valid)
    (hf : (sectionsPK X.E s.z (some q)).Sec a f) (hr : 0 < r)
    {U : ι → (P.obj (F.obj s)).DCut}
    (hu : ∀ i, (F.test P (some q) s (U i)).Kill a f r) :
    (F.test P (some q) s (⨆ i, U i)).Kill a f r := by
  simp only [kill_iff hp hs hf hr] at *
  exact iSup_le hu

theorem cylinder [SplitAPI] (F : Bank X S) (h : s.Join t d)
    (hf : (sectionsPK X.E t.z (some q)).Sec a f) (hr : 0 < r) :
    kernel F P d a f r = F.prect P s t d ⊤ (kernel F P t a f r) := by
  have j := hf.step h.right r
  exact F.powHom_dker_right h
    (h.step_right_join j ((hf.mono h.z_right).step h.valid r))
    j hp hf hr.le

end

/-! ## Site tests

The Weierstrass test at a dyadic site kills the packet at that site,
since a power is divisible by the torsion section. We use that kill
locally at q.
-/

section
open scoped ComplexOrder
open Horiz FMat

variable {s : Shape} {i : Axis} {x : ℝ} {r : ℚ}

lemma pmark_sec [PMarkAPI] (hs : s.Valid) (hi : i ∈ s.z) (g : Dyad)
    {n : ℕ} (hn : pmarkPeriod g ∣ n) :
    (sectionsPK X.E s.z none).Sec (n • i.sq) (pmark X.E .E i.row g n) := by
  have row := WallRow.axis_uniform hi hs.unif_z
  exact secPK_none (i.rawWidth.nsmul n) ((RealWidthIn.sq hi).nsmul n).2
    (nsmul_nonneg (outer_nonneg _) _) (pmark_mem X.E row.row hn)

lemma site_kill [PMarkAPI] [MarkAPI] [MulAPI] [TorsAPI] [Weier.Divisibility]
    (hs : s.Valid) (hi : i ∈ s.z) (g : Dyad)
    (hx : x ≤ (r : ℝ)) (hr : 0 < r) (k : Weier) :
    (F.gen s (F.J s i.row g x)).Kill (k.weight i) (k.testAt X.E i (site X.E g)) r := by
  let n := pmarkPeriod g
  have pos := pmarkPeriod_pos g.isOfFinAddOrder
  have nn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have y : (F.gen s (F.J s i.row g x)).Kill (n • i.sq) (pmark X.E .E i.row g n) (r / n) := by
    have sec := pmark_sec (X := X) hs hi g dvd_rfl
    apply F.kill_gen_of_le (sec.step hs _) sec (div_pos hr (Nat.cast_pos.mpr pos))
    rw [Bank.actPow, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, div_mul_cancel₀ _ nn]
    have row := WallRow.axis_uniform hi hs.unif_z
    have eq := F.mulLaw.congr (.dec hs (row.smul hs.unif_z.2 r))
      (ok_tors X.E row.row g.isOfFinAddOrder hr.le)
      (tors_power X.E _ _ dvd_rfl pos hr.le)
    rw [← eq]
    exact (F.J_le_j hs row hx).trans_eq (F.j_eq hr.le)
  obtain ⟨f, sf, eq⟩ := k.pmark_div X.E hi (hs.unif_z.1 hi) (site X.E g)
    (show pmarkPeriod g ∣ n from dvd_rfl)
  have z := (y.mul sf).congr (add_sub_cancel _ _) eq.symm
  have z' := z.root (k.testAtPK_none X.E hi _) pos
  rwa [mul_div_cancel₀ _ nn] at z'

lemma site_sec [MarkAPI] [SupOrdAPI] [SectionsAPI] {J : Scope} (hq : X.E.Good q)
    (k : Weier) (hi : i ∈ J) (g : Dyad) :
    (sectionsPK X.E J (some q)).Sec (k.weight i) (k.testAt X.E i (site X.E g)) := by
  refine k.testAtPK X.E hi (by rintro _ h; cases h; exact hq) _ ?_
  intro a e
  by_cases z : site X.E g = 0
  · rw [z, k.coord_zero] at e; contradiction
  · rw [k.coord_some z] at e
    cases e
    exact fun _ => value_int k hq g

variable [TestAPI] [PMarkAPI] [MarkAPI] [MulAPI] [TorsAPI]
  [Weier.Divisibility] [SupOrdAPI] [SectionsAPI]

lemma site_test (hp : PlaceOK S P (some q)) (hq : X.E.Good q)
    (hs : s.Valid) (hi : i ∈ s.z) (g : Dyad)
    (hx : x ≤ (r : ℝ)) (hr : 0 < r) (k : Weier) :
    (F.test P (some q) s (P.dspec _ (F.J s i.row g x))).Kill
      (k.weight i) (k.testAt X.E i (site X.E g)) r :=
  (site_kill F hs hi g hx hr k).dspec hp hs (site_sec hq k hi g)

end

/-! ## Three shapes -/

/-- The fresh shape separates from the old pair. -/
structure Scene (n : ℕ) where
  low : Shape
  high : Shape
  pair : Shape
  fresh : Shape
  all : Shape
  a : Axis
  b : Axis
  f : Axis
  two : low.Join high pair
  three : fresh.Join pair all
  ha : a ∈ low.z
  hb : b ∈ high.z
  unary : fresh.Unary f n
  pos : 0 < n

/-- Line obtained from an axis and shape. -/
abbrev line (i : Axis) (s : Shape) : Line S.A where
  obj := F.obj s
  pkt _ := F.J s i.row

/-- Charge for each leaf. -/
def chip (n : ℕ) : ℚ := 0.002 * n

namespace Scene

variable {n : ℕ} (D : Scene n) (P : S.A.Point)

local notation "L" => line F D.a D.low
local notation "H" => line F D.b D.high
local notation "B" => line F D.f D.fresh

include D in
lemma chip_pos : 0 < chip n :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr D.pos)

lemma fresh_depth : Transfer.r * n ≤ (chip n : ℝ) := by
  unfold chip
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Transfer.r]
  exact (sub_le_self _ (sq_nonneg _)).trans (by norm_num [Transfer.t])

lemma low_depth : 0.00100001 * (n : ℝ) ≤ (chip n : ℝ) := by
  unfold chip
  push_cast
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

lemma high_depth :
    0.00100001 * ((q.val * n : ℕ) : ℝ) ≤ ↑((q.val : ℚ) * chip n) := by
  rw [Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left low_depth (Nat.cast_nonneg _)

lemma total {ρ : ℚ} (hρ : ρ < 0.0001) (hn : 0 < n) :
    let r := chip n + chip n + (chip n + (chip n + ρ + ρ))
    r ≤ 0.03 * n ∧ 30 * r < n := by
  dsimp only [chip]
  have h : (1 : ℚ) ≤ n := Nat.one_le_cast.mpr hn
  constructor
  · linarith only [hρ,h]
  · linarith only [hρ,h]

variable [SplitAPI]

def e₂ : P.obj (F.obj D.pair) ≅ₒ P.obj ((L).obj ⊗ᵦ (H).obj) :=
  P.mapIso (F.splitIso D.two)

/-- Comparison with the three-factor space in the two-grid criterion. -/
def e₃ : P.obj (F.obj D.all) ≅ₒ P.obj ((B).obj ⊗ᵦ (L).obj ⊗ᵦ (H).obj) :=
  (P.mapIso (F.splitIso D.three)).trans (P.tensIsoMap (.refl _) (D.e₂ F P))

lemma box (x y) :
    (D.e₃ F P).dmap (P.dbox _ _ x y) =
      F.prect P D.fresh D.pair D.all x ((D.e₂ F P).dmap y) := by
  rw [e₃, Iso.trans_hom, Hom.comp_dmap, P.tensIsoMap_hom,
    P.dmap_tensHom_dbox_epi (Iso.surjective _) (Iso.surjective _),
    Iso.refl_hom, Hom.id_dmap]
  rfl

lemma triple (x y z) :
    (D.e₃ F P).dmap (P.dbox _ _ x (P.dbox _ _ y z)) =
      F.prect P D.fresh D.pair D.all x (F.prect P D.low D.high D.pair y z) :=
  D.box F P _ _

/-! ## Kill the two grids -/

variable [TestAPI] [PMarkAPI] [MarkAPI] [MulAPI] [Horiz.TorsAPI]
  [Weier.Divisibility] [SupOrdAPI] [SectionsAPI]

variable (k : Weier)

local notation "xA" => k.pencil X.E D.a
local notation "xB" => k.pencil X.E D.b
local notation "xF" => k.pencil X.E D.f

lemma low_kill (hp : PlaceOK S P (some q))
    (hq : X.E.Good q) (G : Finset Dyad) :
    (F.test P (some q) D.all
      ((D.e₃ F P).dmap (lowGrid P B L n (H).obj G))).Kill
      (k.weight D.a + k.weight D.f)
      (bracket xA xF) (chip n + chip n) := by
  have good : ∀ p, some q = some p → X.E.Good p := by rintro _ ⟨⟩; exact hq
  have a := k.pairPK X.E (D.three.z_right (D.two.z_left D.ha)) good
  have f := k.pairPK X.E (D.three.z_left D.unary.mem) good
  rw [lowGrid, Hom.dmap_iSup]
  refine kill_span hp D.three.valid (a.bracket f) (add_pos D.chip_pos D.chip_pos) fun g => ?_
  rw [D.triple]
  exact bracket_same a f (o := k.coord (site X.E g))
    (((site_test F hp hq D.two.left D.ha g low_depth D.chip_pos k).prect_left hp
      D.two _).prect_right hp D.three _)
    ((site_test F hp hq D.three.left D.unary.mem g fresh_depth D.chip_pos k).prect_left
      hp D.three _)

variable [AC.BarePlace.EvalGap]
  {G : Finset Dyad} {K : Amb} [NumberField K]
  {s : G × Spot K (some q) → Dyad}
  (hs : ∀ (g : G) (v : Spot K (some q)), v.Frob X.E 1 g (s (g, v)))
  {ρ : ℚ} (ht : 0 < (ρ : ℝ) * logp q)
  (hq : X.E.Good q) (hρ : 0 < ρ)
include hs hq hρ

local notation "Pq" => AC.Place.point (S.place q) _ ht
local notation "leaves" => pieceSpot S ht (H) ((q.val * n : ℕ) : ℝ)

lemma high_kill :
    (F.test Pq (some q) D.all
      ((D.e₃ F Pq).dmap (highGrid Pq B n (L).obj (H).obj s leaves))).Kill
      (k.weight D.f + q.val • k.weight D.b)
      (bracket xF (xB ^ q.val)) (chip n + (chip n + ρ + ρ)) := by
  have hp := placeOK_local S q ht
  have good : ∀ p, some q = some p → X.E.Good p := by rintro _ ⟨⟩; exact hq
  have b := k.pairPK X.E (D.three.z_right (D.two.z_right D.hb)) good
  have f := k.pairPK X.E (D.three.z_left D.unary.mem) good
  rw [highGrid, Hom.dmap_iSup]
  refine kill_span hp D.three.valid (f.bracket (b.pow _))
    (add_pos D.chip_pos (add_pos (add_pos D.chip_pos hρ) hρ)) ?_
  rintro ⟨g,v⟩
  have shutter := (S.place q).shutter ht ((S.splits K (some q)).branch v)
  refine bracket_frob f b k (hs g v) (F.kill_prime q ht D.three.valid _ le_rfl)
    (secPK_const (fun _ => value_int k hq g)) ?_ ?_ ?_
  · exact F.kill_spot v ht D.three.valid
      (shutter.carry _ (piece_supported shutter ..))
      le_rfl (fun _ => error_int k hq _ _) (error_small k hq (hs g v))
  · rw [D.triple]
    exact (site_test F hp hq D.three.left
      D.unary.mem _ fresh_depth D.chip_pos k).prect_left hp D.three _
  · rw [D.triple]
    have pos := mul_pos (Nat.cast_pos.mpr q.prop.pos) D.chip_pos
    exact (((site_test F hp hq D.two.right D.hb g high_depth pos k).thin
      (shutter.stays _ _)).prect_right hp D.two _).prect_right hp D.three _

/-! ## Chain the kills and apply the two-grid criterion -/

variable [SpectatorAPI]

theorem shadow (hsmall : ρ < 0.0001) :
    ∃ Z, Shadows Pq B L n (H).obj G s leaves Z ∧
      (F.test Pq (some q) D.pair ((D.e₂ F Pq).dmap Z)).Kill
        (k.weight D.a + q.val • k.weight D.b)
        (bracket xA (xB ^ q.val)) (0.03 * n) := by
  have hp := placeOK_local S q ht
  have good : ∀ p, some q = some p → X.E.Good p := by rintro _ ⟨⟩; exact hq
  have a := k.pairPK X.E (D.two.z_left D.ha) good
  have b := (k.pairPK X.E (D.two.z_right D.hb) good).pow q.val
  have sec := a.bracket b
  have pos : 0 < 0.03 * (n : ℚ) := mul_pos (by norm_num) (Nat.cast_pos.mpr D.pos)
  simp only [kill_iff hp D.two.valid sec pos]
  refine ⟨(D.e₂ F Pq).dcomap _, ?_, ((D.e₂ F Pq).dmap_dcomap _).le⟩
  apply (D.e₃ F Pq).dmapIso.le_iff_le.mp
  change (D.e₃ F Pq).dmap _ ≤ (D.e₃ F Pq).dmap _
  rw [D.box, (D.e₂ F Pq).dmap_dcomap, ← cylinder hp F D.three sec pos,
    ← kill_iff hp D.three.valid (sec.mono D.three.z_right) pos]
  have lo := D.low_kill F Pq k hp hq G
  have hi := D.high_kill F k hs ht hq hρ
  obtain ⟨cost,width⟩ := total hsmall D.pos
  exact ((lo.thin (Hom.dmap_mono _ inf_le_left)).chain
    (hi.thin (Hom.dmap_mono _ inf_le_right)) hp good D.three D.unary a b width).mono cost

theorem conclude (hsmall : ρ < 0.0001)
    (T : (L).obj.DCut) (U : (H).obj.DCut)
    (hit : ∀ Z, Shadows Pq B L n (H).obj G s leaves Z →
      0.98 * len (T ⊗ᵈ U) ≤ len ((Pq).dspec _ (T ⊗ᵈ U) ⊓ Z)) :
    ∃ Y ≤ (Pq).dspec _ (F.rect D.low D.high D.pair T U),
      0.98 * len (F.rect D.low D.high D.pair T U) ≤ len Y ∧
      (F.test Pq (some q) D.pair Y).Kill (k.weight D.a + q.val • k.weight D.b)
        (bracket xA (xB ^ q.val)) (0.03 * n) := by
  obtain ⟨Z,hz,hk⟩ := D.shadow F k hs ht hq hρ hsmall
  refine ⟨(D.e₂ F Pq).dmap ((Pq).dspec _ (T ⊗ᵈ U) ⊓ Z), ?_, ?_,
    hk.thin (Hom.dmap_mono _ inf_le_right)⟩
  · exact (Hom.dmap_mono _ inf_le_left).trans_eq
      ((Pq).dmap_dspec_iso (F.splitIso D.two) _)
  · have e : len (F.rect D.low D.high D.pair T U) = len (T ⊗ᵈ U) :=
      (F.splitIso D.two).fiber.len_dmap _
    rw [(D.e₂ F Pq).len_dmap, e]
    exact hit Z hz

end Scene

variable [SplitAPI] [TestAPI] [PMarkAPI] [MarkAPI] [MulAPI] [Horiz.TorsAPI]
  [Weier.Divisibility] [SupOrdAPI] [SectionsAPI] [SpectatorAPI]

variable {F} {i : Fin X.a} {c : ℚ}

theorem Hit.test {n : ℕ} {ρ : ℚ} {T U} (hit : Hit F i c n ρ q T U)
    (hn : 0 < n) (hρ : 0 < ρ) (hsmall : ρ < 0.0001) (hq : X.E.Good q) :
    C14.Test F i c n ρ q T U := by
  obtain ⟨G,K,nf,gal,s0,hs,h⟩ := hit
  intro _ ht k _ s t a b
  let u := (slot X i 3).line c n
  have two : s.Join t (s+t) :=
    ((slot_valid X i 1).line ..).join ((slot_valid X i 2).line ..)
      (slot_apart_n (by decide)).line
  have un := (slot_valid X i 3).unary c n
  have three : u.Join (s+t) (u+(s+t)) :=
    ((slot_valid X i 3).line ..).join two.valid
      ((Shape.apart_add_right ..).mpr ⟨(slot_apart_n (by decide)).line,
        (slot_apart_n (by decide)).line⟩)
  let D : Scene n :=
    ⟨s,t,s+t,u,u+(s+t),a,b,(slot X i 3).z,two,three,
      Finset.mem_singleton_self _,Finset.mem_singleton_self _,un,hn⟩
  exact D.conclude F k (s := fun j => s0 j) hs ht hq hρ hsmall T U (h ht)

theorem Offered.compare {p R} (h : Offered F i c p R) :
    Compare F p R i c := by
  intro n hn
  obtain ⟨ρ,hρ,small,ev⟩ := h n hn
  refine ⟨ρ,hρ,small,?_⟩
  filter_upwards [ev, goodPrimes_cofinite X.E] with q hit hq
  intro T U hT hU
  exact (hit T U hT hU).test hn hρ small hq

/-! ## Conclusion -/

variable [C13.TabAPI] [SlotAPI] [SharpAPI] [Loom.TapeResults]

public theorem proof : Theorem where
  step F _ hC h := by
    obtain ⟨R₀,u⟩ := offer hC h
    exact ⟨R₀, fun R hR p hp i c => (u R hR p hp i c).compare⟩

end OAI.NumberTheory.BSD.C14.Second
