module

public import OAI.NumberTheory.Langlands.Calibration.SwayAPI
public import OAI.NumberTheory.Langlands.Calibration.Optimal
public import OAI.NumberTheory.Langlands.Calibration.Euler
import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Aligning two probe models on supported objects

We restrict the full module action to a full additive, not triangulated,
subcategory. To solve the PP inequalities there we need length agreement
on the slightly larger support containing cones.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Calibration

open scoped Ac
open _root_.CategoryTheory Limits ActionA Law

variable {C : TriCat.{0}} {w w' : C → ℝ}
  {A B D : Ac.{0}} [Abel B] [Abel D] [Measured B] [Measured D]

public lemma Rhythm.unique (r : Rhythm w) (s : Rhythm w') (b : Bounded w)
    {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hX : ∀ n, w (C.shift X n) = w' (C.shift X n))
    (hY : ∀ n, w (C.shift Y n) = w' (C.shift Y n))
    (hZ : ∀ n, w (C.shift Z n) = w' (C.shift Z n))
    (t : C.tri f g) (u : C.tri f' g') :
    r.rk f = s.rk f' := by
  suffices ∀ (n : ℤ) (a a' : C.shift X n ⟶ C.shift Y n) (c c' : C.shift Y n ⟶ C.shift Z n),
      C.tri a c → C.tri a' c' → r.rk a = s.rk a' by
    specialize this 0
    rw [C.shift_zero, C.shift_zero, C.shift_zero] at this
    exact this _ _ _ _ t u
  obtain ⟨N, hN⟩ := (b X).bddAbove
  intro n
  obtain ⟨k, hk⟩ := exists_nat_gt (N - n)
  induction k generalizing n with
  | zero =>
    intro a a' _ _ _ _
    have q : w (C.shift X n) = 0 := by
      by_contra he
      have : n ≤ N := hN he
      omega
    linarith [r.src a, s.src a', r.nn a, s.nn a', hX n]
  | succ k ih =>
    intro a a' c c' p q
    obtain ⟨_, p₁⟩ := p.rot (C.susp_shift X n)
    obtain ⟨_, p₂⟩ := p₁.rot (C.susp_shift Y n)
    obtain ⟨_, p₃⟩ := p₂.rot (C.susp_shift Z n)
    obtain ⟨_, q₁⟩ := q.rot (C.susp_shift X n)
    obtain ⟨_, q₂⟩ := q₁.rot (C.susp_shift Y n)
    obtain ⟨_, q₃⟩ := q₂.rot (C.susp_shift Z n)
    have eq := ih _ (by omega) _ _ _ _ p₃ q₃
    linarith only [eq, r.cohom p, r.cohom p₁, r.cohom p₂, s.cohom q, s.cohom q₁, s.cohom q₂,
      hY n, hZ n, hX (n+1)]

@[expose] public def FitsModel (F : AF C.ac D) (w : C → ℝ) : Prop :=
  F.Cohom ∧ ∀ X, len D (F.sample X) = w X

@[expose] public def FitsModel.rhythm {F : AF C.ac D} (h : FitsModel F w) : Rhythm w where
  rk f := (len D).rk (F.map (C.packMor f))
  nn _ := (len D).rk_nonneg _
  cohom _ _ _ _ _ t := ((len D).rk_add (h.1 t)).trans (h.2 _)

private lemma FitsModel.seq {F : AF C.ac B} (h : FitsModel F w) {G : AF B D}
    (g : G.Scales 1) : FitsModel (F.seq G) w :=
  ⟨fun _ _ _ _ _ t => g.exact.map_exact (h.1 t),
    fun X => (g.len_eq _).trans (h.2 X)⟩

variable {U V : ℕ → C → Prop} {k N : ℕ}

namespace IsSupport

public lemma shift (h : IsSupport U) {X : C} (x : U k X) (n : ℤ) : U k (C.shift X n) :=
  TriCat.shift_ind (by simpa) (fun n => h.susp (C.susp_shift X n)) n

private lemma iso (h : IsSupport U) {X Y} (e : X ≅ Y) (y : U k Y) : U k X :=
  h.retract _ _ e.hom_inv_id y

private lemma inter (l : IsSupport U) (r : IsSupport V) :
    IsSupport (fun n X => U n X ∧ V n X) where
  mono _ _ le _ h := ⟨l.mono le _ h.1, r.mono le _ h.2⟩
  zero _ := ⟨l.zero _, r.zero _⟩
  retract _ _ _ _ _ e y := ⟨l.retract _ _ e y.1, r.retract _ _ e y.2⟩
  sum _ _ _ x y := ⟨l.sum x.1 y.1, r.sum x.2 y.2⟩
  susp _ _ _ e := and_congr (l.susp e) (r.susp e)
  ext _ _ _ _ _ t x y := ⟨l.ext t x.1 y.1, r.ext t x.2 y.2⟩

private lemma rk {F : AF C.ac B} {G : AF C.ac D} (h : IsSupport U) (le : 2 * k ≤ N)
    (agree : ∀ X, U N X → w X = w' X) (b : Bounded w)
    (hf : FitsModel F w) (hg : FitsModel G w') {X Y : C.ac} (x : U k (C.unpack X))
    (y : U k (C.unpack Y)) (f : Mor X Y) :
    (len B).rk (F.map f) = (len D).rk (G.map f) := by
  have same {n} (e : n ≤ N) {Z} (z : U n Z) (m) : w (C.shift Z m) = w' (C.shift Z m) :=
    agree _ (h.shift (h.mono e _ z) m)
  obtain ⟨Z,g,t⟩ := C.cone f.untri
  obtain ⟨_,r⟩ := t.rot (C.shift_one _)
  have z := h.ext r.ext y (h.shift x 1)
  exact hf.rhythm.unique hg.rhythm b (same (by omega) x) (same (by omega) y)
    (same (by omega) z) t t

end IsSupport

variable [Tensor A] {S : ActionA C.ac A} {T : ActionA D A}

/-- Compatibility square without needing a witness explicitly at S X a.
Used after restricting further along a moving endofunctor. -/
public structure Aligned (F G : ModFun S T) (p : C.ac → Prop) where
  eta (X : C.ac) : p X → IsoA (F X) (G X)
  natural {X Y} (x : p X) (y : p Y) (f : Mor X Y) :
    F.map f ≫ₐ (eta Y y).hom = (eta X x).hom ≫ₐ G.map f
  move {X Y} (x : p X) (y : p Y) (a : A) (f : Mor (S X a) Y) :
    T.map (eta X x).hom (aid a) ≫ₐ (G.move X a).hom ≫ₐ G.map f =
      (F.move X a).hom ≫ₐ F.map f ≫ₐ (eta Y y).hom

variable (p : FullSub C.ac) (st : ∀ X : p.cat, ∀ a, p.mem (S (p.incl X) a))

private def sub : ActionA p.cat A where
  obj X a := ⟨_, st X a⟩
  map f g := S.map (p.incl.map f) g
  map_aid X := S.map_aid (p.incl X)
  map_seq f g := S.map_seq (p.incl.map f) (p.incl.map g)
  add_map f g := S.add_map (p.incl.map f) (p.incl.map g)
  map_add f := S.map_add (p.incl.map f)
  assoc X a b := p.liftIso (S.assoc (p.incl X) a b)
  assoc_nat f := S.assoc_nat (p.incl.map f)
  unit X := p.liftIso (S.unit (p.incl X))
  unit_nat f := S.unit_nat (p.incl.map f)

private def restr (F : ModFun S T) : ModFun (sub p st) T where
  toAF := p.incl.seq F.toAF
  move X := F.move (p.incl X)
  natural f := F.natural (p.incl.map f)
  assoc X := F.assoc (p.incl X)
  unit X := F.unit (p.incl X)

private def align (F G : ModFun S T) (t : ModTrans (restr p st F) (restr p st G))
    (iso : ∀ X, (t.app X).IsIso) : Aligned F G p.mem where
  eta X x := (iso ⟨X, x⟩).iso
  natural {X Y} x y f := t.natural (X := ⟨X,x⟩) (Y := ⟨Y,y⟩) f
  move {X Y} x y a f := by
    let g : Mor (sub p st ⟨X,x⟩ a) ⟨Y,y⟩ := f
    change T.map (t.app ⟨X,x⟩) (aid a) ≫ₐ ((restr p st G).move ⟨X,x⟩ a).hom ≫ₐ
      (restr p st G).map g = _
    erw [← Mor.seq_assoc, t.natural_move, Mor.seq_assoc, ← t.natural]
    rfl

variable [Abel A] [Measured A] [TensorMeasured A] [AllLengths A]

private lemma IsSupport.act (h : IsSupport U) (r : Regular S) {X : C.ac}
    (x : U k (C.unpack X)) (a : A) : U k (C.unpack (S X a)) := by
  have u : U k (C.unpack (S X (tUnit A))) := h.iso (S.unit X).untri x
  have large (n : ℕ) : ∃ b, n ≤ len A b ∧ U k (C.unpack (S X b)) := by
    induction n with
    | zero => exact ⟨tUnit A, by rw [len_tUnit]; norm_num, u⟩
    | succ n ih =>
      obtain ⟨b, l, v⟩ := ih
      exact ⟨bip b (tUnit A), by simpa [len_tUnit],
        h.iso ((S.left X).bipIso b _).untri (h.sum v u)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (len A a)
  obtain ⟨b, l, v⟩ := large n
  obtain ⟨d, e⟩ := AllLengths.exists_len (C := A) _ (sub_nonneg.mpr (hn.le.trans l))
  obtain ⟨i⟩ := r.uniform X (bip a d) b (by simp [e])
  have sum := h.iso ((S.left X).bipIso a d).symm.untri (h.iso i.untri v)
  exact h.retract _ _ biprod.inl_fst sum

public theorem overlap [EnvelopeAPI] (join : JoinPrinciple A) (reg : Regular S)
    (l : IsSupport U) (r : IsSupport V) (le : 2 * k ≤ N)
    (pw : Probe S w) (pw' : Probe S w')
    (agree : ∀ X, U N X ∧ V N X → w X = w' X) :
    ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E) (T : ActionA E A) (F G : ModFun S T),
      T.IsRealizable ∧ FitsModel F.toAF w ∧ FitsModel G.toAF w' ∧ Nonempty
      (Aligned F G (fun X => U k (C.unpack X) ∧ V k (C.unpack X))) := by
  let I n X := U n X ∧ V n X
  have h : IsSupport I := l.inter r
  let p : FullSub C.ac := ⟨fun X => I k (C.unpack X), h.zero _, fun x y => h.sum x y⟩
  have st (X : p.cat) a : p.mem (S (p.incl X) a) := h.act reg (p.incl_mem X) a
  obtain ⟨B, _, _, S₁, F, r₁, _, hF⟩ := pw.model
  obtain ⟨D, _, _, S₂, G, r₂, _, hG⟩ := pw'.model
  change FitsModel F.toAF w at hF
  change FitsModel G.toAF w' at hG
  let P := restr p st F
  let Q := restr p st G
  obtain ⟨E, _, _, T, i, j, t, real, _, hi, hj, opt⟩ := joint join r₁ r₂ P Q
  refine ⟨E, _, _, T, F.seq i, G.seq j, real, hF.seq hi, hG.seq hj, ⟨align p st _ _ t ?_⟩⟩
  have mass (X : p.cat) : len B (P X) = len D (Q X) :=
    (hF.2 (C.unpack (p.incl X))).trans
      ((agree _ (h.mono (show k ≤ N by omega) _ (p.incl_mem X))).trans (hG.2 _).symm)
  have rk {X Y : p.cat} (f : Mor X Y) :
      (len B).rk (P.map f) = (len D).rk (Q.map f) :=
    h.rk le agree pw.bounded hF hG (p.incl_mem X) (p.incl_mem Y) (p.incl.map f)
  intro X
  change (t.app X).IsIso
  refine iso_of_kernel ((hi.len_eq _).trans ((mass X).trans (hj.len_eq _).symm))
    ((opt X 0).mpr ?_)
  intro a _ Y Z f g
  simp only [TLaw.ppLen, TLaw.pull_rk, TLaw.pull_mass, law_mass, law_rk, zero_mul, add_zero,
    mass, rk, le_refl]

end OAI.NumberTheory.Langlands.Calibration
