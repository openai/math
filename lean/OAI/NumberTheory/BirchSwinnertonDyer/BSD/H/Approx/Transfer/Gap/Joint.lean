module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Resize

/-!
# The intermediate system for a box

We add to (x, packet) one sum record. On the Long side we estimate
the price below by inserting the Long box (back-flow fee) and
separating the sum into a packet copy. On the Short side we estimate it
above by starting with the Short box and buying the anchor and sum
records.

This is the local core of the transfer, with fees in `GapFee` and
`Flow`; `cert` puts it into the global certificate language, allowing
the packet to be financed market-by-market (rotated frames).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap

open _root_.Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical

variable {F : Level}
open Reel
variable (g : Gap F) {I : Type} [Fintype I] {c : ℝ}

open scoped NNReal

variable (Y : g.Pad I) (u : Submean F)

/-- The sum record in stock language. -/
def addRead (p : g.Row I × (I → 𝓞 g.D.K)) : I → 𝓞 g.D.K := g.word p.1 + p.2

def mid : Mid F (g.Row I) :=
  Mid.plus Y (.record g.tap.place g.addRead)

lemma height_mid : (g.mid Y).height ≤ Y.height := Mid.height_plus ..

def both (p : g.Row I × Y.Label) : I → 𝓞 g.D.K :=
  g.word p.1 + Y.sym p.2

def join (c : ℝ) (B : Desk u (g.Row I)) : Desk u (g.Row I × Y.Label) :=
  pair B (packet g Y u c) * recAt (c • g.tap) (g.both Y)

/-- Start with B including a long anchor holding. -/
def joint (c : ℝ) (C : Desk u (g.Row I)) :=
  g.join Y u c (C * recAt (c • g.A) id)

lemma run_mid (c : ℝ≥0) (C : Desk u (g.Row I)) :
    C * (g.mid Y).run g.A c u.place =
      push Prod.fst (g.joint Y u c C) := by
  rw [mid, Mid.run_plus, Config.play_record, Reel.pull_record, mul_comm C, ← push_mul]
  unfold joint join pair packet both addRead recAt
  rw [map_mul, Reel.pull_record]
  simp only [id_eq]
  congr 1
  ac_rfl

lemma base_mid (c : ℝ) : (g.mid Y).base u = u.lens.press (packet g Y u c) := by
  rw [mid, Mid.base_plus, packet, Lens.press_shift]

omit [Fintype I] in
lemma joint_mul (c) (C B : Desk u (g.Row I)) :
    g.joint Y u c C * pull Prod.fst B =
      pair (C * B) (packet g Y u c) * recAt (c • g.A) Prod.fst *
        recAt (c • g.tap) (g.both Y) := by
  rw [joint,join,pair,pair,map_mul,map_mul,pull_recAt]
  simp only [id_eq]
  ac_rfl

variable {g u} {C : Desk u (g.Row I)}

lemma good_joint (good : u.lens.Good (C * recAt 0 id)) :
    u.lens.Good (g.joint Y u c C) := by
  let a := c • g.A
  let B := C * recAt a id
  let P := packet g Y u c
  have gx : u.lens.Good B := u.lens.stable_record a.place good
  have hx : DeskZoom.Holds B (fun _ => a.place) id :=
    (DeskZoom.holds_record _ _).mul_left _
  have h : DeskZoom.Holds (pair B P) (fun _ => a.place) (g.both Y) :=
    ((hx.pull Prod.fst).mul _).zip_call (((held_packet Y u c).pull Prod.snd).mul_left _)
      (fun x y => g.word x + y)
  exact (record_cost (gx.pair (good_packet Y u c)).1 h _).good

omit [Fintype I] in
lemma holds_joint (C : Desk u (g.Row I)) :
    DeskZoom.Holds (g.joint Y u c C) (fun _ => (c • g.A).place) Prod.fst := by
  have hx := (DeskZoom.holds_record (fun _ => (c • g.A).place) id).mul_left C
  exact ((hx.pull Prod.fst).mul _).mul _

def low (g : Gap F) (Y : g.Pad I) :=
  2*g.L * Y.entropy g.e.val + Fintype.card I * (g.peel + g.rent - 2*g.L*g.bar)

def high (g : Gap F) (I : Type) [Fintype I] :=
  Fintype.card I * (g.peel + g.rent + g.err)

variable {Y} {R : Desk u g.Symbol}

lemma long_depth (c : ℝ≥0)
    (deep : g.Deep u.place) (hy : g.Loaded Y) (f : g.Film u.place c R) :
    u.lens.Depth (reps I R) ((g.mid Y).run g.A c u.place)
      ((g.mid Y).base u + (c:ℝ)*g.low Y - u.lens.pin (reps I R)) := by
  intro C g0
  rw [run_mid,Lens.good_push,Lens.press_push,base_mid _ _ _ c]
  have gj := good_joint (c := c) Y g0
  have gx := f.stable.reps I g0
  refine ⟨gx,gj,?_⟩
  let a := (c:ℝ) • g.A
  let t := (c:ℝ) • g.tap
  have fee := f.range deep Prod.fst (g.back_fit _ c.coe_nonneg) gj (fun i => by
    have cut := hy.cut gj.live (a := a) (f := Prod.snd)
      ((dvd_mul_left ..).trans (dvd_mul_right ..)) i
    have hsum : DeskZoom.Holds (g.joint Y u c C) (fun _ => t.place) (g.both Y) :=
      (DeskZoom.holds_record _ _).mul_left _
    exact cut.back c.coe_nonneg ((holds_joint Y C).comp (fun p => g.word p i))
      (hsum.comp (· i)))
  let P := packet g Y u c
  let B := C * reps I R
  have held : DeskZoom.Holds B (fun _ => a.place) id := (f.held I).mul_left C
  have updated : g.joint Y u c C * pull Prod.fst (reps I R) =ᶠ[u.lens.ul]
      pair B P * recAt t (g.both Y) := by
    rw [joint_mul]
    have h : DeskZoom.Holds (pair B P) (fun _ => a.place) Prod.fst :=
      (held.pull Prod.fst).mul _
    exact h.mul_record.mul (EventuallyEq.refl ..)
  have tap_good := (record_cost (good_packet Y u c) (held_packet Y u c) t).good
  have sep : u.lens.press B + u.lens.press (P * recAt t Y.sym) ≤
      u.lens.press (g.joint Y u c C * pull Prod.fst (reps I R)) := by
    rw [Lens.press_congr updated]
    exact separate (held.comp g.word) gx tap_good (fee.good.congr updated)
  rw [f.pin I deep]
  have ti := hy.tap_inc deep c.coe_nonneg
  have lim := fee.hi
  unfold B P t at sep
  unfold Lens.inc at ti lim
  unfold low
  linarith only [ti,sep,lim,mul_le_mul_of_nonneg_left (g.back_fee u.place c.coe_nonneg)
    (Nat.cast_nonneg (Fintype.card I))]

lemma short_depth
    (deep : g.Deep u.place) (hy : g.Loaded Y) (f : g.Film u.place g.κ R) :
    u.lens.Depth ((g.mid Y).run g.A 1 u.place) (reps I R)
      (u.lens.pin (reps I R) - (g.mid Y).base u - g.high I) := by
  intro C g0
  rw [run_mid,Lens.good_push,Lens.press_push,base_mid _ _ _ 1,NNReal.coe_one]
  have gj := good_joint (c := 1) Y g0
  have gx := f.stable.reps I g0
  refine ⟨gj,gx,?_⟩
  have price := (f.safe Prod.fst gj (holds_joint ..)).2
  rw [joint_mul,one_smul,one_smul] at price
  let B := pair (C * reps I R) (packet g Y u 1)
  obtain ⟨gb,bp⟩ := gx.pair (good_packet Y u 1)
  have bd : pull Prod.fst (reps I R) ∣ B := by
    unfold B; rw [pair,map_mul]
    exact (dvd_mul_left ..).trans (dvd_mul_right ..)
  have bx := f.bounds Prod.fst gb bd
  have grab := vector_fee gb (fun p => g.word p.1) g.A (g.primary_fit _ g.κ_pos.le)
    deep (fun _ _ => g.dec_cube _) bx
  rw [show recAt g.A (fun p => g.word p.1) =
    (recAt g.A Prod.fst : Desk u (g.Row I × Y.Label)) from
    record_congr _ (fun _ _ => g.word_injective.eq_iff)] at grab
  have tap := vector_fee grab.good (g.both Y) g.tap (g.before_fit _) deep.wide
    (fun i p => hy.plus i p.2 (p.1 i)) (fun i => by
      have cut := hy.cut grab.good.live (a := (1:ℝ) • g.A) (f := Prod.snd)
        ((dvd_mul_left ..).trans (dvd_mul_right ..)) i
      rw [one_smul] at cut
      exact cut.before
        (((DeskZoom.holds_record (fun _ => g.A.place) Prod.fst).mul_left B).comp
          (fun p => g.word p i))
        ((bx i).mul grab.good.live))
  rw [f.pin I deep]
  have gi := grab.hi
  have ti := tap.hi
  unfold Lens.inc at gi ti
  unfold high
  linarith only [price,bp,gi,ti,mul_le_mul_of_nonneg_left (g.short_fee u.place)
    (Nat.cast_nonneg (Fintype.card I))]

variable (g)
variable {s : Finset (FPlace F)} {L S : World s g.Symbol}

/-- Per-lane overhead in addition to market price. -/
def overhead (s : Finset (FPlace F)) :=
  g.slab.share * (World.mass s * g.L *
    (2*g.D.deg*Real.log 2 + g.m*g.ε*loss g.P))

lemma bar_eq :
    g.bar = g.req.U g.D.deg + g.slab.share * g.D.deg * Real.log 2 := by
  rw [bar,capacity,Real.log_mul (by norm_num) (by exact_mod_cast g.Mpos.ne')]
  simp only [req,Request.U,Request.width,Stamp.len]
  ring

lemma budget (s : Finset (FPlace F)) (Y : g.Pad I) [Nonempty I] (q : Quote)
    (e : (Packet.val g.e Y).E = q.E) (h : (Packet.val g.e Y).h ≤ q.h) :
    (g.mid Y).height + World.mass s * (g.high I - g.low Y) ≤
      Fintype.card I * (g.req.price g.D.deg (2 * g.L * World.mass s) q + g.overhead s) := by
  have pos : 0 < (Fintype.card I:ℝ) := by positivity
  simp only [Packet.val,Nat.card_eq_fintype_card] at e h
  have e' := (div_eq_iff pos.ne').mp e
  have h' := ((g.height_mid Y).trans ((div_le_iff₀ pos).mp h))
  refine (add_le_add h' le_rfl).trans ?_
  rw [high,low,e',bar_eq,err,Request.price]
  calc
    _ = Fintype.card I *
        (q.h + 2*g.L*World.mass s*g.req.D g.D.deg q + g.overhead s) := by
      rw [overhead,Request.D]
      ring
    _ ≤ _ := by
      have p : 0 ≤ World.mass s := Finset.sum_nonneg (fun _ _ => (wf_pos _).le)
      have := g.L_pos
      gcongr
      exact le_posPart _

/-- Certificate financed by one packet market. -/
theorem cert (c : ℝ≥0) (q : Quote)
    (hy : Possible g.basis g.D.τ g.req q)
    (deep : ∀ v : s, g.Deep v.val)
    (left : ∀ v : s, g.Film v.val c (L v))
    (right : ∀ v : s, g.Film v.val g.κ (S v))
    {p : ℝ} (price : g.req.price g.D.deg (2*g.L*World.mass s) q ≤ p) :
    World.Cert g.A c L S (p + g.overhead s) := by
  obtain ⟨n,hn,resize⟩ := hy.realize
  refine ⟨fun u hu => (left ⟨_,hu⟩).stable, fun u hu => (right ⟨_,hu⟩).stable, n,hn,?_⟩
  intro k hk dvd
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨Y,fit,e,h,also⟩ := resize (Fin k) (by rwa [Nat.card_fin])
  have loaded : g.Loaded Y := ⟨fit,also⟩
  have cost := g.budget s Y q e h
  rw [Fintype.card_fin] at cost
  refine ⟨g.mid Y,g.low Y,g.high (Fin k), cost.trans (by gcongr), ?_⟩
  intro u hu
  exact ⟨long_depth c (deep ⟨_,hu⟩) loaded (left ⟨_,hu⟩),
    short_depth (deep ⟨_,hu⟩) loaded (right ⟨_,hu⟩)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap
