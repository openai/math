module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Diode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio.Proof

/-!
# Color assembly

Reweight Tate transports by powers of p aligning the pieces' times
into a common window of diameter strictly less than log p. On sensors
at a prime distinct from p, upon restriction by a p-pin these transports
are induced by a map on the total seam. The proof is by splitting by
reweighted character. Uses `Ratio`'s mechanism computing transports of
known character via a pin bridge.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Dye

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot Ratio
open scoped Cut

variable {ι : Type*}

section
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]

variable (A : T ⥤ C) {a b : Cut T}

private theorem drop_thin (le : b ≤ a) (ps) :
    (Deck.plain A).drop (.thin le (ps:=ps)) = shrink (QSlot A ps) le := by
  rw [← cancel_epi ((Deck.plain A).drop .more), Deck.chain]
  simp only [Deck.plain]
  rw [res_cons_pi, res_cons_pi]; exact (π_res _ _ _ ((Press.single le).restrict _)).symm

variable {y : T} {W : C}

private theorem patch_unique {ps : List (Cut T)} (unit : UnitCut (QSlot A (a::ps)) b)
    (f : W ⟶ ((Deck.plain A).slot (a::ps)).obj y)
    (g : W ⟶ ((Deck.plain A).slot (b::ps)).obj y) :
    ∃! h : W ⟶ ((Deck.plain A).slot ((a+b)::ps)).obj y,
      h ≫ ((Deck.plain A).drop (.thin le_self_add)).app y = f ∧
      h ≫ ((Deck.plain A).drop (.thin le_add_self)).app y = g := by
  have pb := (isPullback_shrink (QSlot A ps) unit.reg).map ((evaluation _ _).obj y)
  have z : IsZero ((QSlot (QSlot A (a::ps)) [b]).obj y) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    have := unit.inc_iso y
    rw [← cancel_epi ((π _ [b]).app y), Category.comp_id, comp_zero,
      ← cancel_epi (inc _ b y), comp_zero]
    exact π_kills _ _ _ _ List.mem_cons_self
  rw [drop_thin A le_self_add, drop_thin A le_add_self]
  refine ⟨pb.lift f g (z.eq_of_tgt ..), ⟨pb.lift_fst ..,pb.lift_snd ..⟩, ?_⟩
  rintro h ⟨l,r⟩
  exact pb.hom_ext (l.trans (pb.lift_fst ..).symm) (r.trans (pb.lift_snd ..).symm)

variable {A} {leaf : ι → Cut T}
variable (k : Cut T) (t : ∀ i, W ⟶ ((Deck.plain A).slot [leaf i]).obj y)

private structure Concert (a : Cut T) (v : ι → Cut T) : Prop where
  sub i : v i ≤ leaf i
  top i : v i ≤ a
  fits : ∃ f : W ⟶ ((Deck.plain A).slot [a,k]).obj y, ∀ i,
    f ≫ ((Deck.plain A).drop (.thin (top i))).app y =
      t i ≫ ((Deck.plain A).drop ((Press.single (sub i)).trans .head)).app y

private theorem Concert.add {k t} {v w : ι → Cut T}
    (ca : Concert (A:=A) (leaf:=leaf) (W:=W) (y:=y) k t a v)
    (cb : Concert k t b w)
    (unit : UnitCut (QSlot A [a,k]) b)
    (each : ∀ i, UnitCut (QSlot A [v i,k]) (w i))
    (le : ∀ i, v i + w i ≤ leaf i) :
    Concert k t (a+b) (v+w) := by
  obtain ⟨f,hf⟩ := ca.fits
  obtain ⟨g,hg⟩ := cb.fits
  obtain ⟨h,⟨hl,hr⟩,-⟩ := patch_unique A unit f g
  refine ⟨le, fun i => add_le_add (ca.top i) (cb.top i), h, fun i => ?_⟩
  let tsm (c : Cut T) (l : c ≤ leaf i) :=
    t i ≫ ((Deck.plain A).drop ((Press.single l).trans (.head (ps:=[k])))).app y
  apply (patch_unique A (each i) (tsm _ (ca.sub i)) (tsm _ (cb.sub i))).unique
  · constructor
    · rw [Category.assoc, Deck.chain_app,
        ← Deck.chain_app _ (.thin le_self_add) (.thin (ca.top i)),
        ← Category.assoc, hl, hf]
    · rw [Category.assoc, Deck.chain_app,
        ← Deck.chain_app _ (.thin le_add_self) (.thin (cb.top i)),
        ← Category.assoc, hr, hg]
  · constructor <;> rw [Category.assoc, Deck.chain_app]

private theorem null_of_concert [Fintype ι] {P : Panel ι T} {X : Deck T C}
    {k : Cut T} {d : T}
    (B : P.Split (Deck.plain A)) (hk : k ≤ P.fee) (u : ι → ℕ)
    (f : ∀ i, Sat (X.slot [P.leaf i]) ((Deck.plain A).slot [P.leaf i]) d)
    (fit : ∀ m, Concert k
      (fun i => (X.drop (P.read i)).app m ≫ (u i • (f i).app m (m+d) le_rfl))
      P.page P.leaf) :
    B.Null k u f := by
  apply Sat.ext
  intro m z hz
  obtain ⟨g,hg⟩ := (fit m).fits
  have hz' : m+d + P.fee ≤ z := by rwa [add_assoc]
  rw [Sat.sum_app, Sat.zero_app, ← B.short hk hz' _ g hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Sat.nsmul_app, Panel.Split.packet, Sat.append_app, Sat.prepend_app,
    Sat.comp_app', Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.assoc]

end

open Real

/-- Families with shifted times differing by strictly less than a period. -/
@[expose] public def Aligned (p : Nat.Primes) (E : ι → Cut Seam) (j : ι → ℕ) : Prop :=
  ∀ i l u v, 0 < (E i).val u → 0 < (E l).val v →
    |u.t + j i * log p.val - (v.t + j l * log p.val)| < log p.val

variable {p ℓ : Nat.Primes} {E : ι → Cut Seam} {j : ι → ℕ}

open P3 in
private theorem Aligned.uniform (h : Aligned p E j) (hp : p ≠ ℓ)
    {i l : ι} {u v : TimeAxis} (hu : 0 < (E i).val u) (hv : 0 < (E l).val v)
    {q : Phase p} (e : u • q = v • q) (n : ℕ) :
    (p.val ^ j i : ℕ) * χ ℓ n u.g = (p.val ^ j l : ℕ) * χ ℓ n v.g := by
  wlog le : j i ≤ j l generalizing i l u v
  · exact (this hv hu e.symm (le_of_not_ge le)).symm
  have d : |u.t - v.t - ((j l - j i : ℕ) : ℝ) * log p.val| < log p.val := by
    rw [Nat.cast_sub le]
    convert h i l u v hu hv using 2
    ring
  rw [χ_winding ℓ n hp _ d q e, ← mul_assoc, ← Nat.cast_mul, ← pow_add,
    Nat.add_sub_cancel' le]

private theorem Aligned.split (h : Aligned p E j) (hp : p ≠ ℓ) (n : ℕ)
    (P : (ι → Cut Seam) → Prop)
    (pure : ∀ e ≤ E, ∀ r, (∀ i u, 0 < (e i).val u →
      (p.val ^ j i : ℕ) * χ ℓ n u.g = r) → P e)
    (merge : ∀ a b, a+b ≤ E → (∀ i l, Cold p (a i) (b l)) → P a → P b → P (a+b)) : P E := by
  suffices ∀ t : Finset (ZMod (ℓ.val ^ n)), ∀ e ≤ E,
      (∀ i u, 0 < (e i).val u → (p.val ^ j i : ℕ) * χ ℓ n u.g ∈ t) → P e from
    this Finset.univ E le_rfl fun _ _ _ => Finset.mem_univ _
  intro t
  induction t using Finset.induction with
  | empty =>
    intro e le lt
    exact pure e le 0 fun i u hu => (Finset.notMem_empty _ (lt i u hu)).elim
  | insert r t _ ih =>
    intro e le lt
    choose a b sum ha hb using (fun i => dye ℓ n (e i) ((p.val ^ j i : ℕ) * · = r))
    have s : e = a+b := funext sum
    rw [s] at le lt ⊢
    have ea : a ≤ a+b := fun _ => le_self_add
    have eb : b ≤ a+b := fun _ => le_add_self
    refine merge a b le ?_ (pure a (ea.trans le) r ha) (ih b (eb.trans le) ?_)
    · intro i l u v hu hv q eq
      apply hb l v hv
      rw [← h.uniform hp (hu.trans_le ((ea.trans le) i u))
        (hv.trans_le ((eb.trans le) l v)) eq n]
      exact ha i u hu
    · intro i u hu
      exact (Finset.mem_insert.mp (lt i u (hu.trans_le (eb i u)))).resolve_left (hb i u hu)

open Finset

private theorem of_sum_pos (s : Finset ι) (a : ι → Cut Seam) (u)
    (h : 0 < (∑ i ∈ s, a i).val u) : ∃ i ∈ s, 0 < (a i).val u := by
  let f : Cut Seam →+ ℝ := ⟨⟨fun z => z.val u,rfl⟩,fun _ _ => rfl⟩
  change 0 < f _ at h
  rw [map_sum] at h
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

open LegTwist

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {x y : I} {a b : ℝ} {w : Wrd I}
variable {ps qs : List (Cut (STw ℓ I))} {s : Cut ℝ}

omit [Finite I] [LinearOrder I] in
private theorem edge_le {e f : Cut Seam} (h : e ≤ f) :
    (edgeCut y x e : Cut (STw ℓ I)) ≤ edgeCut y x f :=
  OrderHomClass.mono (LegTwist.pair y x) (show e.val ≤ f.val from h)

public abbrev plane (S : Sense R ℓ I) (v : Wrd I) :=
  Deck.plain (S.X v)

private theorem press (h : Press ps qs) : S.Restr ps qs :=
  fun _ => h.restrict _

private theorem route {rs} {u v : Wrd I} {f : WOp u v} (hf : f.Heard S qs)
    (l : Press ps qs) (j : Press qs rs) (k : ℕ) (m n) (h) :
    (((plane S u).drop l).app m ≫ (k • (f.eval S qs).app m n h)) ≫
        ((plane S v).drop j).app n =
      ((plane S u).drop (l.trans j)).app m ≫ (k • (f.eval S rs).app m n h) := by
  have e : (f.eval S qs).app m n h ≫ ((plane S v).drop j).app n =
      ((plane S u).drop j).app m ≫ (f.eval S rs).app m n h :=
    (hf.res_eval (press j) ..).symm
  rw [Category.assoc, Preadditive.nsmul_comp, e, ← Preadditive.comp_nsmul, Deck.chain_app_assoc]

private theorem concert_heard {P : Panel ι (STw ℓ I)} {k c} {e : ι → Cut (STw ℓ I)}
    {u v : Wrd I} {f : ι → WOp u v} {g : WOp u v}
    (hf : ∀ i, (f i).Heard S [P.leaf i]) (hg : g.Heard S [c,k])
    (hi : Press [P.page] [c,k]) (sub : ∀ i, e i ≤ P.leaf i) (low : ∀ i, e i ≤ c)
    {m n} (pf : ∀ i, m + STw.ofTT ℓ (f i).cost ≤ n) (pg : m + STw.ofTT ℓ g.cost ≤ n)
    (w : ι → ℕ) (r : ℕ)
    (eq : ∀ i, r • (g.eval S [e i,k]).app m n pg =
      w i • ((f i).eval S [e i,k]).app m n (pf i)) :
    Concert (A:=S.X v) k (fun i => ((plane S u).drop (P.read i)).app m ≫
      (w i • ((f i).eval S [P.leaf i]).app m n (pf i))) c e := by
  refine ⟨sub, low,
    ((plane S u).drop hi).app m ≫ (r • (g.eval S [c,k]).app m n pg), fun i => ?_⟩
  exact ((route hg hi (.thin (low i)) r m n pg).trans
    (congrArg (_ ≫ ·) (eq i))).trans
    (route (hf i) _ ((Press.single (sub i)).trans .head) (w i) m n (pf i)).symm

omit [Finite I] [LinearOrder I] in
private theorem bridge_cost :
    STw.ofTT ℓ (bridge p x y a b w).cost = 0 := by
  simp [bridge, WAtom.cost, hide, seek]

private theorem color_bridge {e f : Cut Seam} {t : Bool} {U : Pole}
    (l : Lit S ps x y p s e) (le : e ≤ f)
    (ok : (hop w y x b a f t U).Admits S ps)
    (d : ℕ) (r : ZMod (ℓ.val ^ S.n)) (color : ∀ z, 0 < e.val z → d * χ ℓ S.n z.g = r)
    (m n) (h k) :
    r.val • ((bridge p x y a b w).eval S ps).app m n h =
      d • ((hop w y x b a f t U).eval S ps).app m n k := by
  have c := bridge_cost (p:=p) (x:=x) (y:=y) (a:=a) (b:=b) (w:=w) |>.le.trans (hop_props ok).2.2.2
  have eq := l.acc.eq ((bridge_shows (w:=w) (a:=a) (b:=b) l r).relax c) ((ok.shows (fitsHop le)).nsmul d) (by
    intro g hg
    obtain ⟨t0,ht⟩ := labels hg
    have : d * χ ℓ S.n (g y / g x) = r := color ⟨t0,g y / g x⟩ ht
    rw [Pi.smul_apply, test_hop, ← this, mul_smul, Nat.cast_smul_eq_nsmul])
  simpa only [Sat.relax_app,Sat.nsmul_app] using congrArg (fun f => f.app m n k) eq

variable [Fintype ι]

private theorem Aligned.concert (h : Aligned p E j) (hp : p ≠ ℓ)
    (ne : x ≠ y)
    {k page : Cut (STw ℓ I)} {leaf : ι → Cut (STw ℓ I)}
    (pin : k = STw.ordPin ℓ x (pp p s))
    (total : page = edgeCut y x (∑ i, E i))
    (slot : leaf = fun i => edgeCut y x (E i))
    (compact : (∑ i, E i).val.Compact)
    {n W} (t : ∀ i, W ⟶ ((plane S w).slot [leaf i]).obj n)
    (pure : ∀ e ≤ E, ∀ r, (∀ i u, 0 < (e i).val u →
      (p.val ^ j i : ℕ) * χ ℓ S.n u.g = r) →
        Concert k t (edgeCut y x (∑ i, e i)) (fun i => edgeCut y x (e i))) :
    Concert k t page leaf := by
  subst leaf page
  refine h.split hp S.n (fun e => Concert k t (edgeCut y x (∑ i, e i))
    (fun i => edgeCut y x (e i))) pure ?_
  intro a b le cold ca cb
  have unit {u v : Cut Seam} (hu : u ≤ ∑ i, E i) (hv : v ≤ ∑ i, E i)
      (c : Cold p u v) : UnitCut ((plane S w).slot [edgeCut y x u,k]) (edgeCut y x v) :=
    c.unit (S:=S) (ps:=[edgeCut y x u,k]) (compact_smaller compact hu) (compact_smaller compact hv) ne
      (s:=s) (by rw [← pin]; exact S.killed (by simp)) (S.killed List.mem_cons_self) w

  have la : ∑ i, a i ≤ ∑ i, E i := sum_le_sum fun i _ => le_self_add.trans (le i)
  have lb : ∑ i, b i ≤ ∑ i, E i := sum_le_sum fun i _ => le_add_self.trans (le i)
  simp only [Pi.add_apply, sum_add_distrib, edge_add]
  refine ca.add cb (unit la lb ?_) (fun i => ?_) ?_
  · intro u v hu hv
    obtain ⟨i,_,hi⟩ := of_sum_pos univ a u hu
    obtain ⟨l,_,hl⟩ := of_sum_pos univ b v hv
    exact cold i l (u:=u) (v:=v) hi hl
  · apply unit _ _ (cold i i)
    · exact (single_le_sum (f:=a) (fun _ _ => zero_le) (mem_univ i)).trans la
    · exact (single_le_sum (f:=b) (fun _ _ => zero_le) (mem_univ i)).trans lb
  · intro i; rw [← edge_add]; exact edge_le (le i)

variable {P : Panel ι (STw ℓ I)} {k : Cut (STw ℓ I)}
variable {t : ι → Bool} {U : ι → Pole}

public abbrev base (S : Sense R ℓ I) (x : I) (a : ℝ) (w : Wrd I) :=
  plane S (Wrd.ins (.plus .tate) x a * w)

/-- The sensor equation for aligned Tate transports. The compact seams and
pin are in standard orientation: hop x → y; pinned axis x. -/
public theorem Aligned.null (h : Aligned p E j) (hp : p ≠ ℓ) (ne : x ≠ y)
    (total : P.page = edgeCut y x (∑ i, E i))
    (slot : P.leaf = fun i => edgeCut y x (E i))
    (compact : (∑ i, E i).val.Compact)
    (pin : k = STw.ordPin ℓ x (WKey.duration (.finite (ratPlace p)) s)) (fee : k ≤ P.fee)
    (ok : ∀ i, (hop w y x b a (E i) (t i) (U i)).Admits S [P.leaf i])
    {d} (nn : 0 ≤ d) (pay : ∀ i, STw.ofTT ℓ (hop w y x b a (E i) (t i) (U i)).cost ≤ d)
    (B : P.Split (base S y b w)) :
    B.Null (X:=base S x a w) k (fun i => p.val ^ j i) (fun i =>
      ((hop w y x b a (E i) (t i) (U i)).eval S [P.leaf i]).relax (pay i)) := by
  let X := base S x a w
  let Y := base S y b w
  let f i := hop w y x b a (E i) (t i) (U i)
  refine null_of_concert B fee _ _ (fun m => ?_)
  have pd (i) : m + STw.ofTT ℓ (f i).cost ≤ m+d := add_le_add_right (pay i) _
  let v (i) : (X.slot [P.page]).obj m ⟶ (Y.slot [P.leaf i]).obj (m+d) :=
    (X.drop (P.read i)).app m ≫ ((p.val ^ j i) •
      ((f i).eval S [P.leaf i]).app m (m+d) (pd i))
  refine h.concert (S:=S) hp ne (s:=s) pin total slot compact v ?_
  intro e le r color
  let cuts (c : Cut Seam) : List (Cut (STw ℓ I)) := [edgeCut y x c,k]
  let q := ∑ i, e i
  have small : q ≤ ∑ i, E i := sum_le_sum fun i _ => le i
  have one i : e i ≤ q := single_le_sum (fun _ _ => zero_le) (mem_univ i)
  have sub i : edgeCut y x (e i) ≤ P.leaf i := by rw [slot]; exact edge_le (le i)
  have hi : Press [P.page] (cuts q) := by
    rw [total]; exact (Press.single (edge_le small)).trans .head
  have lit {c : Cut Seam} (lc : c ≤ q) : Lit S (cuts c) x y p s c :=
    ⟨ne, hp, compact_smaller compact (lc.trans small), S.killed List.mem_cons_self,
     by rw [show STw.ordPin ℓ x (pp p s) = k from pin.symm]; exact S.killed (by simp [cuts])⟩
  let g := bridge p x y a b w
  have pg : m + STw.ofTT ℓ g.cost ≤ m+d :=
    add_le_add_right (bridge_cost.le.trans nn) _
  refine concert_heard (P:=P) (f:=f) (g:=g) (S:=S)
    (fun i => (ok i).heard) (lit le_rfl).heard hi sub (fun i => edge_le (one i))
    pd pg (fun i => p.val ^ j i) r.val (fun i => ?_)
  exact color_bridge (lit (one i)) (le i)
    ((ok i).res (press ((Press.single (sub i)).trans .head)))
    (p.val ^ j i) r (color i) m _ pg (pd i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Dye
