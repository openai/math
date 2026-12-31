module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Unary
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Pact
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.TestBranch

/-!
# One tile

A BKF test with shift, and integer cutoffs on both ends of an edge.
The algebraic calculations on each tile can later be combined via product rings.
Top-level goal here: establish the Pact identities in `RatR p R`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

lemma extend_inc (f : AinfC p →+* R) (a) :
    extendQ f (incQ p a) = valR p R (f a) :=
  IsLocalization.Away.lift_eq _ (g := (valR p R).comp f) _ _

-- Proof as in BKF.Surface; avoid dependency on surface theory.
lemma phi_inc (i : ℤ) (x) :
    phiQ p i (incQ p x) = incQ p (phi p i x) := by
  have add (i j : ℤ) (y) : phiQ p (i+j) y = phiQ p i (phiQ p j y) := by
    rw [phiQ, zpow_add]; rfl
  have step y : phiQ p 1 (incQ p y) = incQ p (phi p 1 y) := by
    rw [phiQ, zpow_one, phi, zpow_one]; exact Witt.Laurent.frob_of y
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [phiQ,zpow_zero,phi_zero]; rfl
  | succ _ _ ih => rw [add_comm, add, ih, step, phi_add]
  | pred _ _ ih =>
    apply (phiQ p 1).injective
    rw [← add, step, ← phi_add, add_comm 1, sub_add_cancel, ih]

abbrev leaf (T : Test p R) (d : ℤ) : AQ p →+* RatR p R :=
  T.yQ.comp (phiQ p d).toRingHom

lemma leaf_inc (T : Test p R) (d : ℤ) (x) :
    leaf T d (incQ p x) = valR p R (T.y (phi p d x)) := by
  change extendQ T.y (phiQ p d _) = _
  rw [phi_inc,extend_inc]

lemma leaf_Xiq (T : Test p R) (d i : ℤ) :
    leaf T d (Xiq p i) = T.yQ (Xiq p (i+d)) := by
  rw [Xiq,Xiq,leaf_inc,phi_ξ,Test.yQ,extend_inc]

lemma leaf_aligned {T : Test p R} {d f i j : ℤ} (hc : T.Clean f)
    (hi : f ≤ i) (e : i = j + d) :
    Associated (T.xQ (Xiq p i)) (leaf T d (Xiq p j)) := by
  rw [leaf_Xiq,← e,Xiq,Test.xQ,Test.yQ,extend_inc,extend_inc]
  exact (hc i hi).map (valR p R)

lemma leaf_miss {T : Test p R} (ht : T.Sound) {d i j : ℤ} (e : i ≠ j + d) :
    IsCoprime (T.xQ (Xiq p i)) (leaf T d (Xiq p j)) := by
  rw [leaf_Xiq,Xiq,Xiq,Test.xQ,Test.yQ,extend_inc,extend_inc]
  refine ht.xξ_yξ _ ?_ e
  rw [← map_natCast (valR p R)]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma leaf_covers {T : Test p R} {d l u r v f : ℤ}
    (lu : l ≤ u) (rv : r ≤ v)
    (hc : T.Clean f) (lo : f ≤ l)
    (cover : ∀ i ∈ Finset.Ico l u, i-d ∈ Finset.Ico r v) :
    T.xQ (Jq p l u) ∣ leaf T d (Jq p r v) :=
  ((shards p lu).map T.xQ).all fun i hi =>
    dvd_trans (leaf_aligned hc (lo.trans (Finset.mem_Ico.mp hi).1)
      (sub_add_cancel i d).symm).dvd
      (((shards p rv).map _).single (cover i hi))

structure Tile (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] where
  T : Test p R
  d : ℤ
  l : ℤ
  u : ℤ
  b : ℤ
  r : ℤ
  v : ℤ

namespace Tile
variable {ι : Type} [Fintype ι] [DecidableEq ι] (t : Tile p R) (K : Kit p ι)

abbrev x := t.T.xQ
abbrev y := leaf t.T t.d
abbrev q := t.v + t.d

structure Good : Prop where
  lu : t.l ≤ t.u
  ru : t.r + t.d ≤ t.u
  uq : t.u ≤ t.q
  qb : t.q ≤ t.b
  sound : t.T.Sound
  clean : t.T.Clean t.u

lemma Good.ub {t : Tile p R} (h : t.Good) : t.u ≤ t.b :=
  h.uq.trans h.qb

lemma Good.rv {t : Tile p R} (h : t.Good) : t.r ≤ t.v :=
  le_of_add_le_add_right (h.ru.trans h.uq)

abbrev X := t.x (Jq p t.l t.u)
abbrev Y := t.y (Jq p t.r t.v)
abbrev H := t.x (Jq p t.u t.b)
abbrev A := t.x (Jq p t.u t.q)
abbrev B := t.x (Jq p t.q t.b)
abbrev Z := t.x (Zq p)

abbrev DR := ((Dq K t.l t.u * Dnq K t.u t.b).map t.x)
abbrev DH := (Dq K t.u t.b).map t.x
abbrev DY := (Dq K t.r t.v).map t.y
abbrev U := (Upq K t.u t.b).map t.x
abbrev P := t.A ^ K.n • (Upq K t.q t.b).map t.x

abbrev C (F : Matrix ι ι R) := t.P K * F.map (valR p R)

/-- An integral matrix clearing transport with a power of Z. -/
structure Marked (N : ℕ) (F : Matrix ι ι R) : Prop where
  fee : K.Fee t.T (t.T.Z ^ N)
  clears : ∃ M, K.Transports t.T t.q M ∧
    F.map t.T.loc = t.T.loc (t.T.Z ^ N) • M

lemma Z_pow (N : ℕ) :
    valR p R (t.T.Z ^ N) = t.Z ^ N := by
  rw [map_pow,Z,x,Test.xQ,Zq,extend_inc]

variable {t} {i : ℤ}

lemma Good.factor (h : t.Good) : t.A * t.B = t.H := by
  rw [A,B,H,← map_mul,Jq_comp p h.uq h.qb]

lemma Good.cop (h : t.Good) : IsCoprime t.A t.B :=
  (Jq_sep p h.uq le_rfl h.qb).map _

lemma Good.covers (h : t.Good) (hi : i ∈ Finset.Ico t.u t.q) :
    i-t.d ∈ Finset.Ico t.r t.v :=
  Finset.mem_Ico.mpr
    ⟨le_sub_iff_add_le.mpr (h.ru.trans (Finset.mem_Ico.mp hi).1),
      sub_lt_iff_lt_add.mpr (Finset.mem_Ico.mp hi).2⟩

lemma Good.dvd (h : t.Good) : t.A ∣ t.Y :=
  leaf_covers h.uq h.rv h.clean le_rfl (fun _ => h.covers)

end Tile

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
