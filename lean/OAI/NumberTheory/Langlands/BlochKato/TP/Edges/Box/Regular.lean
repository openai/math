module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Buffer

/-!
# Passive regularity
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

open Code Wall

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ]

/-- Separation when the meet has passive width zero. -/
def Separates (b : Box E R Γ) (S : Slot E R Γ) : Prop :=
  ∀ A B, b.Fork A B → b.Wide S A → b.Wide S B →
    ∀ r ∈ b.W A, ∀ s ∈ b.W B, r-s ∈ S.Z (A ⊔ B) → r ∈ S.Z A

variable [Division] [TorsionData] [TorsionLaws] [Phases] [InfiniteLaws]

private theorem strip_tests {l} {U V} (e : V-U = charge l) : Tests (strip l) U V :=
  along_tests (theta_mem l) e

variable {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ}

namespace Atlas

variable (a : b.Atlas) (h : b.Valid) (t : b.Track S)
include t

private theorem kill_add (g : b.Wide S C) (l m : Bill) (u : (a.plot S C).X 0)
    (z : (a.plot S C).act (charge l) (strip l) u = 0) :
    (a.plot S C).act (charge (l+m)) (strip (l+m)) u = 0 := by
  have p := a.proper t g
  have e : charge (l+m) - charge l = charge m := by simp [charge_add]
  rw [strip_add, mul_comm,
    ← p.mul p.zero (p.pos _) (p.pos _) (strip_tests (sub_zero _)) (strip_tests e), z,map_zero]

private def Solution (l n : Bill) (x : R) (z : (a.plot S C).X (-charge l)) : Prop :=
  (a.plot S C).act 0 (strip l) z = 0 ∧
  ∃ hx, (a.plot S C).act 0 (strip n) z = (a.plot S C).stamp 0 C ⟨x,hx⟩

private theorem unique (g : b.Wide S C)
    {l n} (d : Disjoint l n) (e : n.total = l.total)
    (neg : b.good S C (-charge l)) {x : R} {z w : (a.plot S C).X (-charge l)}
    (hz : a.Solution l n x z) (hw : a.Solution l n x w) : z = w := by
  obtain ⟨s,_,r⟩ := hz
  obtain ⟨s',_,r'⟩ := hw
  exact ((a.proper t g).koszul neg (theta_coprime d)
    (V := 0) (W := 0) (Y := charge l) (by simp [charge]) (by simp [charge,e]) (by simp)).ext
    (s.trans s'.symm) (r.trans r'.symm)

include h

private theorem solve (g : b.Wide S C)
    {l n} (d : Disjoint l n) (e : n.total = l.total)
    (x : b.W C) (k : (a.plot S C).act (charge l) (strip l) ((a.plot S C).stamp 0 C x) = 0)
    {A} (le : C ≤ A) (neg : b.good S A (-charge l)) :
    ∃ z : (a.plot S A).X (-charge l), a.Solution l n x z := by
  obtain ⟨i,hi,_⟩ := a.increase t g le
  have p := a.proper t g
  have mt : (a.plot S A).act (charge l) (strip n) (0 : (a.plot S A).X 0) =
      (a.plot S A).act (charge l) (strip l) (i 0 ((a.plot S C).stamp 0 C x)) := by
    rw [← hi.act p.zero (p.pos _) (strip_tests (sub_zero _)),k,map_zero,map_zero]
  obtain ⟨z,hz,rz⟩ := ((a.proper t (h.wide g le)).koszul neg (theta_coprime d)
    (V := 0) (W := 0) (Y := charge l) (by simp [charge]) (by simp [charge,e]) (by simp)).lift mt
  exact ⟨z,hz,h.mono le x.property,
    rz.trans (hi.stamp p.here (by simp [toll_zero]) x ⟨_,_⟩ rfl)⟩

private theorem preserve (g : b.Wide S C) {l n} (e : n.total = l.total)
    (neg : b.good S C (-charge l)) {x : R} {z : (a.plot S C).X (-charge l)}
    (hz : a.Solution l n x z) {A} (le : C ≤ A)
    {i : Bridge (a.plot S C) (a.plot S A)} (hi : Coherent S C A i) :
    a.Solution l n x (i _ z) := by
  have p := a.proper t g
  obtain ⟨s,m,r⟩ := hz
  constructor
  · rw [← hi.act neg p.zero (strip_tests (by simp)),s,map_zero]
  · refine ⟨h.mono le m,?_⟩
    rw [← hi.act neg p.zero (strip_tests (by simp [charge,e])),r]
    exact hi.stamp p.here (by simp [toll_zero]) _ _ rfl

variable [IsOrderedAddMonoid Γ]

private theorem no_twin (sep : b.Separates S) (g : b.Wide S C)
    {l} (x : b.W C) (k : (a.plot S C).act (charge l) (strip l) ((a.plot S C).stamp 0 C x) = 0)
    {r A B} (ha : b.Safe S C l r A) (hb : b.Safe S C l r B)
    (gap : Width.Nonneg (Width.diag r - -charge l))
    (f : b.Fork (A+b.toll r) (B+b.toll r)) :
    (a.plot S C).stamp 0 C x = 0 := by
  obtain ⟨n,d,e⟩ := away l
  let D := A ⊔ B
  let U := Width.diag r
  let Y := D+b.toll r
  have le : C ≤ D := ha.le.trans le_sup_left
  have p := a.proper t (h.wide g le)
  have neg : b.good S D (-charge l) := h.good_mono ha.negative le_sup_left
  have ad : b.At S D r U Y := by
    refine ⟨rfl,rfl,h.wide ha.at_d ?_⟩
    exact add_le_add le_sup_left le_rfl
  obtain ⟨z,hz⟩ := a.solve h t g d e x k le neg
  suffices z = 0 by
    obtain ⟨_,_,gone⟩ := hz
    rw [this,map_zero] at gone
    have zin := (p.ker p.here _).mp gone.symm
    rw [(a.proper t g).ker (here g),t.pull le]
    exact ⟨x.property,zin⟩
  refine p.detect neg gap z ?_
  intro s hs
  have both {T} (ht : b.Safe S C l r T) (et : T ≤ D) :
      ∃ y : b.W Y, (y:R) ∈ b.W (T+b.toll r) ∧
        (a.plot S D).act U s z = (a.plot S D).stamp U Y y := by
    obtain ⟨w,hw⟩ := a.solve h t g d e x k ht.le ht.negative
    obtain ⟨i,hi,_⟩ := a.increase t ht.wide et
    have eq := a.unique t p.wide d e neg hz
      (a.preserve h t ht.wide e ht.negative hw et hi)
    have at' : b.At S T r U (T+b.toll r) := ⟨rfl,rfl,ht.at_d⟩
    obtain ⟨v,ev⟩ := (a.proper t ht.wide).onto at' ((a.plot S T).act U s w)
    refine ⟨⟨v,h.mono (add_le_add et le_rfl) v.property⟩, v.property, ?_⟩
    rw [eq, ← hi.act ht.negative at'.good hs,←ev]
    exact hi.stamp at' rfl _ _ rfl
  obtain ⟨v,hv,ev⟩ := both ha le_sup_left
  obtain ⟨w,hw,ew⟩ := both hb le_sup_right
  have z' : (v:R) - (w:R) ∈ S.Z Y :=
    (p.ker ad (v-w)).mp (by rw [map_sub, ←ev, ←ew, sub_self])
  have zv := sep _ _ f ha.at_d hb.at_d _ hv _ hw (by rw [←sup_add]; exact z')
  change (a.plot S D).act U s z = 0
  rw [ev, p.ker ad]
  exact t.mono (add_le_add le_sup_left le_rfl) zv

theorem regular [PosSMulMono ℝ Γ] (sep : b.Separates S) (g : b.Wide S C) :
    (a.plot S C).Regular := by
  intro l
  refine (injective_iff_map_eq_zero _).mpr ?_
  have p := a.proper t g
  intro u k
  obtain ⟨x,rfl⟩ := p.onto p.here u
  obtain ⟨m,_,_,_,gap,ha,hb,f⟩ := h.fork S C l
  exact a.no_twin h t sep g x (a.kill_add t g l m _ k) ha hb gap f
