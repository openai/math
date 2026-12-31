module
public import OAI.AlgebraicGeometry.Langlands.TrCurve.RegularTest
public import OAI.AlgebraicGeometry.Langlands.Trim

/-!
Reduction of the core identity on lattices to regular ones.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory
@[expose] public section

variable {ℓ : ℕ} [Fact ℓ.Prime] {T U V : Tower ℓ}

def cap (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) : ℤ_[ℓ] := ↑(ℓ^(n+1) : ℕ)

attribute [local instance] Tower.objModule

def red (h : T.Sound) (n) : Reduction (cap ℓ n) (T.obj n) where
  L := T.lim
  finite := h.finite
  free := h.free
  π := { T.π n with map_smul' := Tower.map_smul_padic _ (T.killed n) }
  surj := h.surj n
  ker x := by
    change x.val n = 0 ↔ _
    simp only [cap, Nat.cast_smul_eq_nsmul]
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := h.ker n _ hx
      exact ⟨_,rfl⟩
    · rintro ⟨_,rfl⟩
      rw [Tower.lim.nsmul_val, T.killed]

def ratTrace (t : T.Hom T) := LinearMap.trace ℚ_[ℓ] _ t.Q
def intTrace (t : T.Hom T) := LinearMap.trace ℤ_[ℓ] _ t.lim

lemma rat_int (h : T.Sound) (t : T.Hom T) :
    ratTrace t = algebraMap ℤ_[ℓ] ℚ_[ℓ] (intTrace t) :=
  letI := h.free
  letI := h.finite
  t.lim.trace_baseChange ℚ_[ℓ]

lemma separate_iff (x y : ℤ_[ℓ]) : x = y ↔ ∀ n, rem (cap ℓ n) x = rem (cap ℓ n) y := by
  constructor
  · rintro rfl _; rfl
  · intro h
    apply sub_eq_zero.mp
    refine Tower.separate_mod ℓ _ fun k => (Tower.mod_zero ..).mpr ?_
    cases k with
    | zero => exact ⟨_, by rw [pow_zero,one_smul]⟩
    | succ n =>
      obtain ⟨z,e⟩ : cap ℓ n ∣ x-y := rem_zero.mp (by rw [map_sub, h, sub_self])
      exact ⟨z, by rw [e, cap, nsmul_eq_mul]⟩

lemma rat_identity (h : T.Sound) (k : U.Sound) (l : V.Sound)
    (t : T.Hom T) (u : U.Hom U) (v : V.Hom V) :
    ratTrace t - ratTrace u = ratTrace v ↔
      ∀ n, rem (cap ℓ n) (intTrace t) - rem (cap ℓ n) (intTrace u) =
        rem (cap ℓ n) (intTrace v) := by
  rw [rat_int h,rat_int k,rat_int l, ← map_sub,
    (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]).eq_iff, separate_iff]
  simp only [map_sub]

variable {S : Site} {X : Spc} {p : S.Pt X} {A : Adic ℓ S X}

set_option backward.isDefEq.respectTransparency.types false in
lemma test_rem (M : Test ℓ S X) (path : S.PathBase X)
    (l : Liss A) (s : (A.pt p).Sound) (a : A.Hom A) (n) :
    rem (cap ℓ n) (intTrace (M.twist l a)) =
      (red (M.sound l path s) n).tr
        (((M.exactOp path p).map (Entry.atPoint p (l.app a n))).comp
          ((M.exactOp path p).op (l.level n))) := by
  symm
  apply Reduction.tr_eq
  intro x
  exact (M.exactOp_at path p _ _).symm

/-- Data of tests and local-trace operator. -/
structure Core (ℓ : ℕ) [Fact ℓ.Prime] (p : S.Pt X) where
  M : Test ℓ S X
  E : Test ℓ S X
  op : ∀ Y, Module.End ℤ_[ℓ] ((shelf ℓ p).V Y)
  natural : ∀ {Y Z} (f : (shelf ℓ p).Hom Y Z) x,
    op Z (f.val x) = f.val (op Y x)

namespace Core
variable (D : Core ℓ p)

set_option backward.isDefEq.respectTransparency.types false in
def action (l : Liss A) : (A.pt p).Hom (A.pt p) where
  app n := (D.op (l.level n)).toAddMonoidHom
  comm n x := (D.natural (Entry.atPoint p (l.step n)) x).symm

def Identity (l : Liss A) (a : A.Hom A) : Prop :=
  ratTrace (D.M.twist l a) - ratTrace (D.E.twist l a) =
    ratTrace ((a.pt p).comp (D.action l))

variable (path : S.PathBase X)

set_option backward.isDefEq.respectTransparency.types false in
def Level (path : S.PathBase X) (l : Liss A) (s : (A.pt p).Sound)
    (a : A.Hom A) (n : ℕ) : Prop :=
  let Y := l.level n
  let f := Entry.atPoint p (l.app a n)
  let M := D.M.exactOp path p
  let E := D.E.exactOp path p
  (red (D.M.sound l path s) n).tr ((M.map f).comp (M.op Y)) -
    (red (D.E.sound l path s) n).tr ((E.map f).comp (E.op Y)) =
      (red s n).tr (f.val.comp (D.op Y))

set_option backward.isDefEq.respectTransparency.types false in
lemma identity_iff (l : Liss A) (s : (A.pt p).Sound) (a : A.Hom A) :
    D.Identity l a ↔ ∀ n, D.Level path l s a n := by
  rw [Identity, rat_identity (D.M.sound l path s) (D.E.sound l path s) s]
  apply forall_congr' fun n => ?_
  rw [test_rem _ path l s, test_rem _ path l s]
  have e : (red s n).tr
      ((Entry.atPoint p (l.app a n)).val.comp (D.op (l.level n))) =
      rem (cap ℓ n) (intTrace ((a.pt p).comp (D.action l))) :=
    Reduction.tr_eq _ _ fun _ => rfl
  rw [← e]
  rfl

variable {G : Type*} [Group G]

/-- A regular lattice for which the identity holds for every deck operator. -/
structure Model (D : Core ℓ p) (q : Loop p →* G) where
  B : Adic ℓ S X
  liss : Liss B
  sound : (B.pt p).Sound
  basis : Module.Basis G ℤ_[ℓ] (B.pt p).lim
  loop (n : ℕ) (γ : Loop p) (g : G) :
    γ.map (liss n) ((basis g).val n) = (basis (q γ * g)).val n
  deck : G → B.Hom B
  move (n : ℕ) (g g' : G) :
    ((deck g).app n).pt p ((basis g').val n) = (basis (g' * g)).val n
  identity (g) : D.Identity liss (deck g)

lemma high (n : ℕ) (x : ℤ_[ℓ]) (hx : x ≠ 0) :
    ∃ k, x * cap ℓ n ∣ cap ℓ k := by
  refine ⟨x.valuation + n, (↑((PadicInt.unitCoeff hx)⁻¹) : ℤ_[ℓ]), ?_⟩
  simp only [cap, Nat.cast_pow]
  rw [add_assoc, pow_add]
  conv_rhs => lhs; lhs; rw [PadicInt.unitCoeff_spec hx]
  rw [mul_assoc (↑(PadicInt.unitCoeff hx) : ℤ_[ℓ]),
    mul_comm (↑(PadicInt.unitCoeff hx) : ℤ_[ℓ]), mul_assoc, Units.mul_inv, mul_one]

set_option backward.isDefEq.respectTransparency.types false in
theorem level_of_model [Finite G] (l : Liss A) (s : (A.pt p).Sound)
    (a : A.Hom A) (n) {q : Loop p →* G} (surj : Function.Surjective q)
    (seen : Seen (shelf ℓ p) q (l.level n)) (m : D.Model q) :
    D.Level path l s a n := by
  let := Fintype.ofFinite G
  obtain ⟨k,hk⟩ := high n (Fintype.card G : ℤ_[ℓ]) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let U : Regular (shelf ℓ p) (cap ℓ k) q (m.liss.level k) :=
    ⟨surj, red m.sound k, m.basis, m.loop k⟩
  refine U.test (shelf_rich path p) hk
    (D.M.exactOp path p) (D.E.exactOp path p) D.op D.natural
    (red (D.M.sound m.liss path m.sound) k)
    (red (D.E.sound m.liss path m.sound) k) ?_
    seen (red s n)
    (red (D.M.sound l path s) n)
    (red (D.E.sound l path s) n) (Entry.atPoint p (l.app a n))
  intro g h d
  have he : h = Entry.atPoint p (m.liss.app (m.deck g) k) :=
    Subtype.ext (U.ext_el _ _ fun i => (d i).trans (m.move k g i).symm)
  subst h
  exact (D.identity_iff path _ m.sound _).mp (m.identity g) k

include path
set_option backward.isDefEq.respectTransparency.types false in
open scoped Topology in
theorem test (l : Liss A) (s : (A.pt p).Sound) (a : A.Hom A)
    (models : ∀ {G : Type 1} [Group G] [Finite G] (q : Loop p →* G),
      (∀ᶠ γ in 𝓝 1, q γ = 1) → Nonempty (D.Model q)) :
    D.Identity l a := by
  rw [D.identity_iff path _ s]
  intro n
  let ρ := ((l n).monodromy p).toHomUnits
  have := (l n).finite p
  have : Finite ρ.range := Finite.of_injective (fun x => ⇑(x.val.val))
    (fun _ _ e => Subtype.ext (Units.ext (DFunLike.coe_injective e)))
  refine D.level_of_model path l s a n
    (q := ρ.rangeRestrict) ρ.rangeRestrict_surjective ?_ (models _ ?_).some
  · intro γ δ e
    have h := congrArg (fun x => x.val.val) e
    exact LinearMap.ext fun y => DFunLike.congr_fun h y
  · filter_upwards [(1 : Loop p).locally_map (l n)] with γ h
    exact Subtype.ext (Units.ext (congrArg AddEquiv.toAddMonoidHom h))

end Core
end
end OAI.AlgebraicGeometry.Langlands.TrCurve
