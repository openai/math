module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Issue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Transit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Out
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.PerfectPitch

/-!
# Transporting representatives on a maritime run
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Probe SharedCat Local Landing Basin Strict Reflex
open Tilt Parity Log P3.Raw Rec P3.Vol P3.Paired Nest
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open Strict.Exit

set_option maxHeartbeats 30000

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}
variable {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} {p : Nat.Primes}
  {Ω : Finset Nat.Primes} {r : Filling.Radius p} {d : ℤ → ℝ}
  {H : B.Harbor Y s S Ω r d} {g : B.Gravel}
  (M : Maritime H g)

local notation "◯" => (some p.val)
local notation:max "♭₀" => Frac.functor ◯
local notation:max "♭" => CategoryTheory.Functor.map ♭₀
local notation:max "𝒬" => Frac.obj ◯
local notation "T" => Torch B.toContext p
local notation "π" => Soundings.Drift.press (H.drift g)
local notation "D" => M.bench.mooring
local notation "E" => Exit.K π D
local notation "F" => flotilla B.R p
local notation "Lo" => M.wharf.lat r₀.ell

variable (h)

abbrev Lodging := Quay M.bench.mooring (loc π) (arch π) (h.pre.cx F)

def beacon (p : Nat.Primes) (m : Marking Y) : Torch B.toContext p ⟶
    (h.pre.cx (flotilla B.R p)).X 1 :=
  B.win p ≫ (keel B.R p).rev.map (h.color m)

private lemma here {P : Probe.{0}} {A G C R N : CochainComplex P.RAb ℤ}
    {J : ∀ i, Slot p (A.X i)} {c t : ℝ} {σ : Seal A J R c t}
    {f : G ⟶ A} {j : G ⟶ C}
    (q : Quay σ f j N)
    {W : P.RAb} {b : 𝒬 W ⟶ 𝒬 (C.X 1)} {y : W ⟶ N.X 1}
    {a : 𝒬 W ⟶ 𝒬 ((σ.KX f j).homology 1)}
    (ha : Seal.Mark ♭₀ σ f j b 0 a) (z : b ≫ ♭ (q.qB.f 1) = ♭ y) :
    ∃ x, IsRep q.lattice ♭₀ 1 x (a ≫ ♭ (homologyMap q.land 1)) ∧
      x ≫ ♭ (q.stable.ι.f 1) = ♭ y := by
  refine ⟨_, q.flag ha, ?_⟩
  rw [Quay.landRep_ι, zero_comp, add_zero, z]

set_option maxHeartbeats 90000 in
theorem lodges :
    (π).Coverage ∧
    (F).toKeel.Bed (h.roc.low.image (ballastR B.R)).term Lo ∧
    ∃ (q : h.Lodging M),
      q.lat = h.pre.lat F Lo ∧
      ∀ (m : Marking Y), ∃ (a : 𝒬 T ⟶ 𝒬 ((E).homology 1)),
        (∀ e, Tied π D (B.archLift H.sup_guard H.hp H.sup_entry m e) a) ∧
        ∃ x, IsRep q.lattice ♭₀ 1 x (a ≫ ♭ (homologyMap q.land 1)) ∧
          x ≫ ♭ (q.stable.ι.f 1) = ♭ (h.beacon p m) := by
  let r := M.run h.roc
  exact ⟨r.1, r.2.1, r.2.2.imp fun q entry =>
    ⟨funext entry.1, fun m =>
      (Glaze.aboard M m).elim fun t ht => ht.2.imp fun _ ha =>
        ⟨ha.1, here q ha.2
          (entry.2 m t (h.color m) (h.paint_eq (m.entry h.entry) (.unit _) ht.1))⟩⟩⟩

namespace Load

variable {h} (k : h.Load)

section delivery
variable {P : Probe.{0}} [P.Saturated]
  {G : Slots (Strong P)} {K : Fleet P p .H} {a : Pre G} {t : Inland P p}
  {J₀ J : K.toKeel.Floor G.term}
  {X : ∀ i, Subobject ((a.cx K).X i)} {st : (a.cx K).IsSub X}
  (e : Delivery a K t J₀ J st)
  {W : P.RAb} {w : ι → (W ⟶ K.rev.obj (G.term 0))}

private def alignment : Aligned p e.N.sum e.d e.B t := ⟨e.calib, e.inter, e.B_eq⟩

local notation "wire" => biproduct.desc w ≫ e.attachment 0
local notation "base" => pad (Slots.sum (G.image K.rev)) J (biproduct.desc w)
local notation "High" => Dials p e.N.sum e.d e.B e.L wire e.stable.complex e.stable.ι.f

open Adic in
private lemma joints {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) (Z : Subobject Y) {A B : Subobject X} {n : ℕ}
    (h : scale p n A ≤ B) :
    scale p n (A.push f ⊔ Z) ≤ B.push f ⊔ Z := by
  rw [scale_nat, Subobject.push_sup, ← scale_nat, ← scale_nat, scale_nat_push]
  exact sup_le_sup (Subobject.push_mono f h) (scale_nat_le ..)

local notation "hol" => hollow e.N.sum e.B

open Adic in
private lemma upstairs (near : Neighbors p base J₀) :
    Close p (fun i : ℤ => (i : ℝ)) e.L hol := by
  obtain ⟨b, hb, cost⟩ := near.cost
  have h (i) : scale p (b i) (e.L i) ≤ hol i ∧ scale p (b i) (hol i) ≤ e.L i := by
    by_cases hi : i = 0
    · subst i
      rw [hollow, Function.update_self, e.blank]
      exact ⟨scale_nat_le .., scale_nat_le ..⟩
    specialize cost i hi
    rw [pad, Function.update_of_ne hi] at cost
    obtain ⟨Z, a, l⟩ := (e.matched i).joint
    rw [hollow, Function.update_of_ne hi, a, l]
    exact ⟨joints _ _ cost.1, joints _ _ cost.2⟩
  exact ⟨.of_poly hb (fun i => (h i).1), .of_poly hb (fun i => (h i).2)⟩

private lemma dials (hw : Spun p w) (near : Neighbors p base J₀) : High := by
  have := e.attach_zero
  refine ⟨e.sq, e.nonneg, (alignment e).rapid, e.blank, upstairs e near,
    hw.adm, ?_, ?_, fun n => inferInstanceAs (Mono (e.L n).arrow),
    fun n => (imageSubobject_mono (e.L n).arrow).trans (Subobject.mk_arrow _), ?_⟩
  · have := hw.mono; infer_instance
  · rw [Functor.map_comp]; have := hw.span; infer_instance
  · intro n
    rw [← CochainComplex.of_d _ e.d]
    exact e.stable.ι.comm n _

private lemma down (hw : Spun p w)
    {R : K.toKeel.Floor G.term} (ref : R = J₀)
    (near : Neighbors p base R) :
    High ∧
    altSum p (pad e.N.sum e.L wire) (Parity.split _ e.B) = altSum p base R := by
  subst R
  have h := dials e hw near
  refine ⟨h, ?_⟩
  exact padded_through near h.neighbors
    (fun i => Through.of_joint (e.attachment i) (e.matched i).mono (e.matched i).ref
      (e.matched i).act (e.matched i).joint)
    e.attach_zero rfl

end delivery

private lemma rides {P : Probe} {A G V : CochainComplex P.RAb ℤ}
    {W J K : P.RAb} {u : A ⟶ G} {f : G ⟶ V}
    {j : G.X 1 ⟶ J} {l : V.X 1 ⟶ K} {v : J ⟶ K} {z : W ⟶ J} {z' : W ⟶ K}
    {a : 𝒬 W ⟶ 𝒬 (A.homology 1)}
    (h : ∃ x, IsRep G ♭₀ 1 x (a ≫ ♭ (homologyMap u 1)) ∧ x ≫ ♭ j = ♭ z)
    (m : f.f 1 ≫ l = j ≫ v)
    (e : z ≫ v = z') :
    ∃ y, IsRep V ♭₀ 1 y (a ≫ ♭ (homologyMap (u ≫ f) 1)) ∧ y ≫ ♭ l = ♭ z' := by
  obtain ⟨x, hx, ex⟩ := h
  rw [homologyMap_comp, Functor.map_comp, ← assoc]
  refine ⟨_, hx.map _, ?_⟩
  rw [assoc, ← Functor.map_comp, m, Functor.map_comp, ← assoc, ex, ← Functor.map_comp, e]

private lemma joins {C : Type*} [Category* C] {X Y Z J K : C} {b : X ⟶ Y} {i : Z ≅ Y}
    {j : Y ⟶ J} {v : J ⟶ K} {z : Z ⟶ K}
    (h : i.hom ≫ j ≫ v = z) :
    (b ≫ j) ≫ v = (b ≫ i.inv) ≫ z := by
  rw [assoc, assoc, ← h, Iso.inv_hom_id_assoc]

section

variable {A : CochainComplex B.R.sat.RAb ℤ}

private lemma reference (h : Q.Call s S) : plate M.wharf.ref r₀.ell = h.sleeve.thread F := by
  funext i
  rw [M.coat, plate, Cloth.ref_eq p _ r₀.ν_ell]
  rfl

set_option maxHeartbeats 60000 in
private lemma charter
    (bed : (F).toKeel.Bed (h.roc.low.image (ballastR B.R)).term Lo)
    {X} (lat : X = h.pre.lat F Lo)
    (st : (h.pre.cx F).IsSub X)
    (u : A ⟶ st.complex) [QuasiIso u]
    (α : Marking Y → (𝒬 T ⟶ 𝒬 (A.homology 1)))
    (lift : ∀ m, ∃ x, IsRep st.complex ♭₀ 1 x (α m ≫ ♭ (homologyMap u 1)) ∧
      x ≫ ♭ (st.ι.f 1) = ♭ (h.beacon p m)) :
    k.Paid α (fare M Q) := by
  have h := k.delivers p Lo bed.blank lat st
  let d := h.choose
  have hpay := down d ((Q.isSpun p).shoe r₀.ell)
    (reference M _) (neighbors_fare M Q)
  exact paid hpay.1
    (u ≫ d.move.hom) (d.calibrate k.verse.s)
    (d.inter_d _)
    (k.insert_at_zero p _ (d.attachment 0) h.choose_spec.1)
    α (fun m => rides (lift m) d.map_one (joins (h.choose_spec.2 m)))
    (alignment d) rfl _ hpay.2

end

theorem looms :
    (π).Coverage ∧ (D).Covers (loc π) ∧
    ∃ α, (∀ m e, Tied π D (B.archLift H.sup_guard H.hp H.sup_entry m e) (α m)) ∧
      Paid («E» := E) k α (fare M Q) := by
  obtain ⟨cov, bed, q, lat, hm⟩ := h.lodges M
  have := q.quasiIso_land
  exact ⟨cov, q.covers, _, (fun m => (hm m).choose_spec.1),
    charter M k bed lat q.stable q.land _ (fun m => (hm m).choose_spec.2)⟩

open Subobject

private lemma plate_foot {C : Type*} [Category* C] [Abelian C] {R : Stack C}
    {x : Rotor R} {t : ℝ} {X : C}
    (i : X ⟶ R.J) (U : Subobject R.J) (V : Subobject ((R.slot t).lane 0))
    (img : imageSubobject i = U)
    (std : x t 0 = V)
    (l : U.push (R.lie t).hom ≤ V) (r : V.push (R.lie t).inv ≤ U) :
    imageSubobject (i ≫ (R.foot t).hom) = plate x t 0 := by
  have h : U.push (R.lie t).hom = V := by
    have g := push_mono (R.lie t).hom r
    rw [← push_comp, Iso.inv_hom_id, push_id] at g
    exact le_antisymm l g
  have z : ((R.slot t).sum 0).inl = 0 := (R.neg t (by decide)).eq_of_src ..
  erw [image_comp, img, Stack.foot, push_comp, h, plate, std, BinSum.subobj, z, push_zero, bot_sup_eq]

local notation "K" => keel B.R p
local notation "lie" => B.pool.J Y

/-- In every low residue plate, degree zero really carries the Lie
lattice: standard completion of pooled Lie, via the very
identification sending pitch to the low wire. Thus also its
repetition in degree one as the echo of lane zero. -/
lemma plate_zero (t : ℝ) :
    imageSubobject (((B.R.W.evalA.obj lie).unitι p ≫ (head B.R p lie).hom)
      ≫ ((B.vista Y p).foot t).hom) = plate M.wharf.ref t 0 := by
  rw [M.coat]
  exact plate_foot (R := B.vista Y p) _
    ((K).wt (B.spire Y).J) ((K).wt (((B.spire Y).slot t).lane 0))
    (Seed.calib_unit F ((bud B.R).obj lie))
    (Cloth.lie p _ t)
    ((obeys B.R p).integral (f := ((B.spire Y).lie t).hom)
      ((B.refrain Y).whole_lie t).integral)
    ((obeys B.R p).integral (f := ((B.spire Y).lie t).inv)
      ((B.refrain Y).whole_lie_inv t).integral)

end Load
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call
