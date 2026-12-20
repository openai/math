module
import OAI.NumberTheory.HeckeWeil.T.Norm.Mass
public import OAI.NumberTheory.BSD.C02.Shear.Calipers
import OAI.NumberTheory.BSD.C02.Mark.Basic
import OAI.NumberTheory.BSD.C02.Shear.Bruhat
import OAI.NumberTheory.BSD.C02.Shear.Digits
import OAI.NumberTheory.HeckeWeil.T.Scored
import OAI.NumberTheory.HeckeWeil.T.Width.Hub

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Shortening

open Filter
open Format
open HeckeWeil.T (Tariff)
open scoped Classical

variable {K : Type} [Field K] {D : Catalog Arena2}

/-! ## Mobility of products -/

section Product

variable {J : Type} [Fintype J] [DecidableEq J]
variable {A : J → Slot} (f : ∀ i, A i → ℝ)

abbrev bulk (A : J → Slot) := Slot.of ((i : J) → A i)

def costFn (a : bulk A) := ∑ i, f i (a i)

theorem ticketPi {c : Tariff K} {m : ∀ i, Matrix (A i) (A i) K} {b : J → ℝ}
    (hm : ∀ i, Ticket c.scalar (f i) (f i) (m i) (b i)) :
    Ticket c.scalar (costFn f) (costFn f)
      (Matrix.of fun a a' => ∏ i, m i (a i) (a' i)) (∑ i, b i) := by
  intro a a'
  rw [Matrix.of_apply, Tariff.scalar_prod, costFn, costFn, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, WithBot.coe_sum]
  exact Finset.sum_le_sum (fun _ _ => hm ..)

variable {F : J → Format Arena2} {R : J → Rack D}
variable (t : ∀ i, A i → F i → R i → K)

def batch (a : bulk A) (x : Format.pi F) (r : Rack.pi R) : K :=
  ∏ i, t i (a i) (x i) (r i)

variable {c : Tariff K} {b : J → ℝ}

section Anchors

variable (u : Finset J)

def agrees (r z : Rack.pi R) : Prop := ∀ i ∈ u, r i = z i

theorem holds (g : (Rack.pi R).Aut)
    (h : ∀ p, p.1 ∉ u → g.pos p = p)
    (r : Rack.pi R) {i} (hi : i ∉ u) :
    g.perm r i = r i := by
  apply (R i).get_injective
  funext x
  change (Rack.pi R).get (g.perm r) ⟨i,x⟩ = (Rack.pi R).get r ⟨i,x⟩
  exact (congrArg _ (h ⟨i,x⟩ hi)).symm.trans (g.comm r ⟨i,x⟩)

theorem agrees_map (g : (Rack.pi R).Aut)
    (h : ∀ p, p.1 ∉ u → g.pos p = p)
    {r z : Rack.pi R} (hr : agrees u r z) :
    agrees u (g.perm r) (g.perm z) := by
  intro i hi
  apply (R i).get_injective
  funext x
  change (Rack.pi R).get (g.perm r) ⟨i,x⟩ = (Rack.pi R).get (g.perm z) ⟨i,x⟩
  obtain ⟨q,e⟩ := g.pos.surjective ⟨i,x⟩
  have hq : q.1 ∈ u := by
    by_contra hn
    apply hn
    rw [← h q hn, e]; exact hi
  rw [← e, g.comm, g.comm, Rack.get_pi, Rack.get_pi, hr _ hq]

/-- For one choice of anchor z on factors u, a center operation
implements the desired action on coefficients at indices agreeing
with z there, vanishing on the others. -/
theorem slice (hp : ∀ i, Portable c.scalar (f i) (t i) (b i))
    (g : (Rack.pi R).Aut) (h : ∀ p, p.1 ∉ u → g.pos p = p)
    (z : Rack.pi R) :
    ∃ m : Matrix (bulk A) (bulk A) K,
      Ticket c.scalar (costFn f) (costFn f) m (∑ i ∈ u, b i) ∧
      ∀ a x r, (∑ a', m a a' * batch t a' x r) =
        if agrees u r z then batch t a x (g.perm r) else 0 := by
  choose n hn he using fun i => (hp i).witness (z i) (g.perm z i)
  let d (i : J) : Matrix (A i) (A i) K := if i ∈ u then n i else 1
  have hd (i) : Ticket c.scalar (f i) (f i) (d i) (if i ∈ u then b i else 0) := by
    unfold d
    split
    · exact hn i
    · exact Ticket.one _ _
  have e := ticketPi f hd
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at e
  refine ⟨_,e,fun a x r => ?_⟩
  change (∑ a' : (∀ i, A i), (∏ i, d i (a i) (a' i)) *
    ∏ i, t i (a' i) (x i) (r i)) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i l => d i (a i) l * t i l (x i) (r i))]
  split
  · rename_i ha
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ u
    · simp only [d, ite_eq_left hi, he, ite_eq_left (ha i hi), agrees_map u g h ha i hi]
    · simp [d, hi, Matrix.one_apply, holds u g h r hi]
  · rename_i ha
    unfold agrees at ha
    push Not at ha
    obtain ⟨i,hi,hn⟩ := ha
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [d, ite_eq_left hi, he, ite_eq_right hn])

theorem act (hna : ¬c.arch) (hp : ∀ i, Portable c.scalar (f i) (t i) (b i))
    (g : (Rack.pi R).Aut) (h : ∀ p, p.1 ∉ u → g.pos p = p) :
    Digits.Mimics c (costFn f) (F := Format.pi F) (batch t) g (∑ i ∈ u, b i) := by
  choose m hb he using slice f t u hp g h
  let r₀ : Rack.pi R := fun _ => Classical.ofNonempty
  let s := Finset.univ.filter fun z : Rack.pi R => ∀ i, i ∉ u → z i = r₀ i
  refine ⟨∑ z ∈ s, m z, Ticket.sum hna (fun z _ => hb z), ?_⟩
  intro a x r
  simp_rw [Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [he]
  let w : Rack.pi R := fun i => if i ∈ u then r i else r₀ i
  have hw : w ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi => ite_eq_right hi⟩
  rw [Finset.sum_eq_single_of_mem w hw]
  · exact ite_eq_left (fun i hi => (ite_eq_left hi).symm)
  intro z hz ne
  apply ite_eq_right
  intro ha
  apply ne
  funext i
  by_cases hi : i ∈ u
  · exact (ha i hi).symm.trans (ite_eq_left hi).symm
  · exact ((Finset.mem_filter.mp hz).2 i hi).trans (ite_eq_right hi).symm

end Anchors

theorem mobile (hna : ¬c.arch) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, Portable c.scalar (f i) (t i) (b i)) :
    Digits.Mobile c (costFn f) (F := Format.pi F) (batch t) (fun p => b p.1) := by
  intro s g hg
  obtain ⟨m,hc,e⟩ := act f t (s.image Sigma.fst) hna hp g
    (fun p hn => hg p (fun hp => hn (Finset.mem_image_of_mem _ hp)))
  exact ⟨m,hc.mono (Finset.sum_image_le_of_nonneg (fun i _ => hb i)),e⟩

theorem turned {G : J → Format Arena2} {d : ∀ i, G i → R i → K}
    (h : ∀ i, (G i).Match (atom (0 : Arena2) (A i) (f i) * F i) (d i) (fun z => t i z.1 z.2)) :
    (Format.pi G).Match (atom (0 : Arena2) (bulk A) (costFn f) * Format.pi F)
      (fun x (r : Rack.pi R) => ∏ i, d i (x i) (r i)) (fun z => batch t z.1 z.2) := by
  let combine (v : ∀ i, R i → K) (r : Rack.pi R) := ∏ i, v i (r i)
  have combine_zero (v : ∀ i, R i → K) (i) (h0 : v i = 0) :
      combine v = 0 :=
    funext fun r => Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h0 (r i))
  refine (Match.pi h combine combine_zero).trans ?_
  refine Match.of_equiv (Equiv.arrowProdEquivProdArrow J (fun i => A i) (fun i => F i))
    ?_ (fun _ => Finset.sum_add_distrib.symm) (fun _ => rfl)
  intro s x y
  change ((s = 0 → (fun i => (x i).1) = (fun i => (y i).1)) ∧
      ∀ i, (F i).rel s (x i).2 (y i).2) ↔
    ∀ i, (s = 0 → (x i).1 = (y i).1) ∧ (F i).rel s (x i).2 (y i).2
  rw [forall_and]
  exact and_congr ⟨fun h i e => congrFun (h e) i, fun h e => funext fun i => h i e⟩ Iff.rfl

end Product

/-! ## Shortening in ink -/

variable {I : Type 1} {C : Canvas I K} {p : Ink C D} {j k : ℝ}

def extra (R : Rack D) (b j : ℝ) : ℝ := 32 * Fintype.card R.Pos * b^2 / j

section Admiss
variable {J : Type} [Fintype J] [DecidableEq J] {R : J → Rack D}
    (hp : p.Sharp k) (hj : 0 < j) (hle : j ≤ k)
    (T : ∀ i, Tile I K (R i)) {b : J → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, (T i).Carried C (b i))

include hp hj hle hb h

theorem test_marks :
    p.val ((Tile.pi T).mark j) ≤ p.val ((Tile.pi T).mark k) +
      ↑(Cost.real C.U ((j-k) * Real.log (Fintype.card (Rack.pi R).Aut) +
        ∑ a : (Rack.pi R).Pos, 32 * (b a.1)^2 / j)) := by
  rw [← Cost.mk_const]
  apply hp.test_le
  filter_upwards [eventually_all.mpr h] with i hi
  intro G L
  choose A f F t hp hmatch using hi
  have := C.full i
  have e := Digits.match_fare (C.price i) (G := G) L (V := .of (Rack.pi R).Aut) id
    (turned f t hmatch)
  refine (e j).trans_le ?_
  refine LE.le.trans_eq (Digits.shorten (C.price i) L (costFn f)
    (F := Format.pi F) (batch t) (C.na i) hj hle (fun _ => hb _)
    (mobile f t (C.na i) hb hp)) ?_
  exact congrArg (· + _) (e k).symm

theorem admiss :
    p.d j (Tile.pi T) ≤
      ∑ i, (p.val (T i) + ↑(Cost.real C.U (extra (R i) (b i) j))) := by
  have hz : (∑ a : (Rack.pi R).Pos, 32 * (b a.1)^2 / j) =
      ∑ i, extra (R i) (b i) j := by
    change (∑ a : (Σ i, (R i).Pos), _) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [extra, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Ink.d, Finset.sum_add_distrib, ← WithBot.coe_sum, ← map_sum]
  refine (add_le_add (test_marks hp hj hle T hb h) le_rfl).trans_eq ?_
  rw [hp.mark, hp.pi, hz, add_assoc, add_assoc, ← WithBot.coe_add, ← WithBot.coe_add,
    ← map_add, ← map_add]
  refine congrArg (_ + ·) (congrArg WithBot.some (congrArg (Cost.real C.U) ?_))
  ring

end Admiss

def tender (hp : p.Sharp k) (hf : p.FiniteFee) (hj : 0 < j) (hle : j ≤ k) :
    p.Tender j where
  offer {R} T v :=
    T.Near C.U ∧ ∃ b : ℝ, 0 ≤ b ∧ T.Carried C b ∧
      v = p.val T + ↑(Cost.real C.U (extra R b j))
  near := fun h => h.1
  admiss T v hv := by
    choose b hb ht he using fun i => (hv i).2
    exact (admiss hp hj hle T hb ht).trans_eq (Finset.sum_congr rfl (fun i _ => (he i).symm))
  wire w := by
    obtain ⟨r,e⟩ := hf (Rack.single w)
    refine ⟨r,?_,0,le_rfl,Tile.carried_wire C _,?_⟩
    · refine ⟨0,Eventually.of_forall fun _ x hx => ?_⟩
      have e : x = 0 := Format.supp_atom 0 (Rack.single w).slot 0 hx
      simp [e]
    · simp [extra, hp.val_wire, e]

public theorem shorten [Ink.ExtendAPI] : ShortenAPI where
  shorten hp hf _ hj hle := by
    obtain ⟨q,hq,_,le,_,bound⟩ := Ink.ExtendAPI.extend hj (Or.inr ⟨_,hle,hp⟩)
      (tender hp hf hj hle)
    exact ⟨q,hq,le,fun {_} _ hn {b} hb ht => bound ⟨hn,b,hb,ht,rfl⟩⟩

/-! ## Shear estimate in ink -/

section Swing

variable {R : Rack D} (A X : I → Slot) (f : ∀ i, A i → ℝ)
  (F : I → Format Arena2)
  (t : ∀ i, A i → F i → X i → R → K) (i : I)
  (G : Format Arena2) (L : G → (R → K) →ₗ[K] K)

def folded : A i → (F i * G) → X i → K :=
  fun a z x => L z.2 (t i a z.1 x)

variable (C)

theorem test_portable {b : ℝ} (hp : Portable (C.tariff i).scalar (f i)
    (fun a (y : F i × R) x => t i a y.1 x y.2) b) :
    Portable (C.tariff i).scalar (f i) (folded A X F t i G L) b := by
  let proj (z : F i) : (F i × R → K) →ₗ[K] (R → K) :=
    { toFun := fun f x => f (z,x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact hp.post (fun z : (F i * G) => (L z.2).comp (proj z.1))

theorem test_swing (d : I → ℝ) :
    C.probe i G L (Tile.swing A X f F t d) =
      (atom (0 : Arena2) (A i) (f i) * (F i * G) * atom (wall (d i)) (X i)).cost
        (C.price i) (fun z => folded A X F t i G L z.1.1 z.1.2 z.2) := by
  have := C.full i
  let e : (((A i × F i) × X i) × G) ≃ ((A i × F i × G) × X i) := {
    toFun := fun (((a,x),y),z) => ((a,x,z),y)
    invFun := fun ((a,x,z),y) => (((a,x),y),z)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Canvas.probe_cost]
  refine Match.cost_eq _ (Match.of_equiv e ?_ ?_ (fun _ => rfl))
  · exact fun _ _ _ => ⟨fun ⟨⟨a,x,z⟩,y⟩ => ⟨⟨⟨a,x⟩,y⟩,z⟩,
      fun ⟨⟨⟨a,x⟩,y⟩,z⟩ => ⟨⟨a,x,z⟩,y⟩⟩
  · rintro ⟨⟨⟨a,x⟩,y⟩,z⟩
    change f i a + ((F i).score x + G.score z) + 0 =
      f i a + (F i).score x + 0 + G.score z
    simp only [add_zero, add_assoc]

end Swing

public theorem shear : ShearAPI where
  shorten := by
    intro I K _ C D p hp R A X f F t j k b h
    apply hp.test_le
    filter_upwards [h] with i hi
    rintro G L
    rw [test_swing, test_swing]
    exact Bruhat.swing (C.price i) (F := F i * G) _ _ (C.na i) hi.1 hi.2.1 hi.2.2.1
      (test_portable C A X f F t i G L hi.2.2.2)

end OAI.NumberTheory.BSD.C02.Shortening
