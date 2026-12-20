module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Basic

/-!
# Raw pricing as a hand; no-layout spectators

`Gen.socket` places an unplaced row.
`Gen.attach` adjoins a spectator.
`Spec.raw` is the raw hand.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {C : Tariff K}
  {R A : Type}

/-- Attach spectator on the left. -/
@[instance_reducible] def attach (z : Gen K Unit) (g : Gen K R) : Gen K R :=
  (z.prod g).rows (fun r => ((),r))

variable [Finite R]

/-- Place row, without scores. -/
@[instance_reducible] def socket {V : View Plane R} (hv : V.Separates) (g : Gen K R) :
    Gen K Unit where
  X := R × g.X
  view := V.prod g.view
  sep := hv.prod g.sep
  s := g.s ∘ Prod.snd
  hs := g.hs.comap _ (fun _ _ _ h => h.2)
  T := Matrix.of fun _ p => g.T p.1 p.2

lemma socket_ne_iff {V : View Plane R} (hv : V.Separates) (g : Gen K R) :
    (socket hv g).T ≠ 0 ↔ g.T ≠ 0 := by
  constructor
  · intro h
    obtain ⟨_, ⟨r,x⟩,p⟩ := exists_ne_T h
    exact T_ne (r := r) (x := x) p
  · intro h
    obtain ⟨r,x,p⟩ := exists_ne_T h
    exact T_ne (r := ()) (x := (r,x)) p

lemma Cheaper.socket_le [ScoreAPI] [C.Full] {g h : Gen K R} {c : ℝ}
    (p : Cheaper C g h c) (P : Price Site C) {V : View Plane R} (hv : V.Separates) :
    ask P (socket hv g) ≤ ask P (socket hv h) + ↑c := by
  let := Fintype.ofFinite R
  let z : Gen K R :=
    { X := R, view := V, sep := hv, s := 0, hs := .zero, T := 1 }
  have eq (a : Gen K R) : ask P (socket hv a) = pin P z a := by
    rw [pin_eq]
    refine ask_iso P (e := Equiv.refl (R × a.X))
      ⟨fun _ _ _ => Iff.rfl, fun i => (zero_add (a.s i.2)).symm, ?_⟩
    rintro _ ⟨r,x⟩
    change a.T r x = ∑ᶠ s, (1 : Matrix R R K) s r * a.T s x
    simp [finsum_eq_sum_of_fintype, Matrix.one_apply]
  rw [eq, eq]
  exact p P z

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Decor

variable {K : Type} [Field K] {τ : Type} (D : Decor τ) {L M : Layout τ}

lemma view_sep (L : Layout τ) : (D.view L).Separates :=
  fun _ _ h => funext fun i => h (D.site (L.tag i)) i rfl

/-- As a Unit-row generator. -/
@[instance_reducible] def asGen (g : Card K D L) := Gen.socket (D.view_sep L) g

/-- No extra legs. -/
@[instance_reducible] def blank (z : Gen K Unit) : Card K D Layout.empty :=
  z.rows (fun _ => ())

lemma view_pack (x y : D.Let L × D.Let M) (p : Plane) :
    (D.view (L ++ₗ M)).rel p (pack L M D.alpha x) (pack L M D.alpha y) ↔
      (D.view L).rel p x.1 y.1 ∧ (D.view M).rel p x.2 y.2 := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h,k⟩ (i|i)
    · exact h i
    · exact k i

lemma view_relabel (e : Hom L M) (x y : D.Let L) (p : Plane) :
    (D.view M).rel p (e.relabel D.alpha x) (e.relabel D.alpha y) ↔
      (D.view L).rel p x y := by
  change (∀ j, p = D.site (M.tag j) → e.relabel D.alpha x j = e.relabel D.alpha y j) ↔
    (∀ i, p = D.site (L.tag i) → x i = y i)
  rw [e.e.symm.surjective.forall]
  simp only [Hom.relabel_apply, cast_inj, ← e.symm.tag_map, Hom.symm_e]

variable {C : Tariff K} (P : Price Site C)

lemma quote_eq (g : Card K D L) : D.quote P g = Gen.ask P (D.asGen g) := rfl

variable [ScoreAPI] [C.Full]

lemma quote_ne_bot (g : Card K D L) : D.quote P g ≠ ⊥ ↔ g.T ≠ 0 := by
  rw [quote_eq, Ne, Gen.ask_eq_bot]
  exact Gen.socket_ne_iff ..

lemma quote_le {g h : Card K D L} {c : ℝ} (p : Gen.Cheaper C g h c) :
    D.quote P g ≤ D.quote P h + ↑c :=
  p.socket_le P (D.view_sep L)

lemma quote_rename (e : Hom L M) (g : Card K D L) :
    D.quote P (D.rename e g) = D.quote P g := by
  rw [quote_eq, quote_eq]
  symm
  refine Gen.ask_iso P (e := (e.relabel D.alpha).prodCongr (Equiv.refl g.X))
    ⟨?_, fun _ => rfl, ?_⟩
  · intro p i j
    exact and_congr_left' (D.view_relabel e i.1 j.1 p).symm
  · rintro _ ⟨x,i⟩
    exact congrArg (fun y => g.T y i) ((e.relabel D.alpha).symm_apply_apply x).symm

lemma quote_prod (g : Card K D L) (h : Card K D M) :
    D.quote P (D.prod g h) = D.quote P g + D.quote P h := by
  rw [quote_eq, quote_eq, quote_eq, ← Gen.ask_prod]
  symm
  refine Gen.ask_iso P (e :=
      (Equiv.prodProdProdComm (D.Let L) g.X (D.Let M) h.X).trans
        ((pack L M D.alpha).prodCongr (Equiv.refl _)))
    ⟨?_, fun _ => rfl, ?_⟩
  · rintro p ⟨⟨x,i⟩,y,j⟩ ⟨⟨x',i'⟩,y',j'⟩
    exact and_and_and_comm.trans (and_congr_left' (D.view_pack (x,y) (x',y') p).symm)

  · intro _ _; rfl

lemma quote_blank (z : Gen K Unit) :
    D.quote P (D.blank z) = Gen.ask P z := by
  let e : D.Let Layout.empty × z.X ≃ z.X :=
    ⟨Prod.snd, fun i => (Classical.arbitrary _, i),
      fun _ => Prod.ext (Subsingleton.elim ..) rfl, fun _ => rfl⟩
  rw [quote_eq]
  refine Gen.ask_iso P (e := e) ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  intro p i j
  exact ⟨fun h => h.2, fun h => ⟨fun k => k.elim, h⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Stamp.Decor

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

variable {K : Type} [Field K] [CharZero K] {I : Type 1} {S : Setup K I}
  {τ : Type} {D : Decor τ} {L : Layout τ} {s : Spec S}

variable [ScoreAPI]

def Spec.raw (s : Spec S) (D : Decor τ) : Hand s D where
  val := s.ordinary D
  ne_bot := by
    intro L g _
    rw [ordinary, Money.bill_ne_bot]
    simp only [Decor.quote_ne_bot]
    exact s.eventually_fst (p := fun i => (g i).T ≠ 0)
  dominates _ := le_rfl
  empty _ := rfl
  prod := by
    intros
    simp only [ordinary, Decor.quote_prod, Money.bill_add]
  rename := by
    intros
    simp only [ordinary, Decor.quote_rename]
  cheaper := by
    intro L g h c _ _ p
    rw [ordinary, ordinary, mkMoney, ← Money.bill_coe, ← Money.bill_add]
    exact Money.bill_mono ((s.eventually_fst.mpr p).mono fun t ht => D.quote_le _ ht)

def Spec.ask (s : Spec S) (z : I → Gen K Unit) : WithBot (Money s.u) :=
  Money.bill s.u (fun t => Gen.ask t.2 (z t.1))

lemma Spec.ask_ne_bot (s : Spec S) {z : I → Gen K Unit} :
    s.ask z ≠ ⊥ ↔ Live S.u z := by
  rw [ask, Money.bill_ne_bot]
  simp only [Ne, Gen.ask_eq_bot]
  exact s.eventually_fst (p := fun i => (z i).T ≠ 0)

omit [ScoreAPI] [CharZero K] in
lemma Decor.attach_eq (D : Decor τ) (z : Gen K Unit) (g : Card K D L) :
    Gen.attach z g = D.rename (Hom.left L) (D.prod (D.blank z) g) := by
  rfl

variable (F : Hand s D) {z : I → Gen K Unit}

lemma Hand.val_blank (hz : Caged S.u z) :
    F.val (fun i => D.blank (z i)) = s.ask z := by
  rw [F.empty hz]
  simp only [Spec.ordinary, Spec.ask, Decor.quote_blank]

lemma Hand.val_attach {g : I → Card K D L} (hz : Caged S.u z) (hg : Caged S.u g) :
    F.val (fun i => Gen.attach (z i) (g i)) = s.ask z + F.val g := by
  simp only [D.attach_eq]
  have hz' : Caged S.u (fun i => D.blank (z i)) := hz
  rw [F.rename (hz'.mul hg), F.prod hz' hg, F.val_blank hz]

end OAI.NumberTheory.BSD.RADCOM.Stamp
