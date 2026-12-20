module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Mechanism

/-! Character orthogonality and invariant descent. -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open CategoryTheory AG AG.Space Function

variable {F : Type} [Field F] {X : Space F} [X.Group] {n : ℤ} {r : ℕ}

lemma deck_translate_comp (a : X (.self F)) (ha : n • a = 0) :
    translate (ofValue a) ≫ (n • 𝟙 X) = n • 𝟙 X := by
  have ha' : n • ofValue a = 0 := by
    apply value_injective
    simpa
  rw [Hom.comp_zsmul, Category.comp_id, translate, smul_add, ← Hom.comp_zsmul,
    ha', Hom.comp_zero, add_zero]

lemma deck_translate_apply (a x : X (.self F)) :
    translate (ofValue a) x = x + a := by
  change x + value (ofValue a) = _
  rw [value_ofValue]

lemma deck_translate_mem_line {L : Line X} {u : X.Fn}
    (hu : u ∈ (L.pull (n • 𝟙 X)).sects)
    (a : X (.self F)) (ha : n • a = 0) :
    (translate (ofValue a)).comap u ∈ (L.pull (n • 𝟙 X)).sects := by
  have h := Line.comap_mem _ (translate (ofValue a)) hu
  rw [← Line.pull_comp, deck_translate_comp _ ha] at h
  exact h

omit [X.Group] in
private lemma eval_mul_inv (u : X.Fnˣ) (x : X (.self F)) :
    u.val x * u⁻¹.val x = 1 :=
  congrArg (Fn.eval x) (Units.mul_inv u)

private lemma noninvariant (hx : Detect X)
    (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ L : Line X, Descends n L)
    {L : Line X} (hne : L.pic ≠ 0)
    (u : X.Fnˣ) (hu : u.val ∈ (L.pull (n • 𝟙 X)).sects) :
    ∃ a : X (.self F), n • a = 0 ∧ ∃ x, u.val (x+a) ≠ u.val x := by
  by_contra! hi
  have e (x y : X (.self F)) (h : n • x = n • y) : u.val x = u.val y := by
    simpa using hi (x-y) (by rw [smul_sub,h,sub_self]) y
  obtain ⟨t,ht,et⟩ := hd L hu e
  obtain ⟨s,hs,es⟩ := hd (-L) (Line.inv_mem hu) (by
    intro x y h
    apply (u.isUnit.map (Fn.eval x)).mul_left_cancel
    change u.val x * _ = u.val x * _
    rw [eval_mul_inv, e x y h, eval_mul_inv])
  have g : t * s = 1 := by
    apply hx.line (Line.mul_mem ht hs) (by rw [add_neg_cancel]; exact Line.one_mem)
    intro x
    obtain ⟨y,rfl⟩ := hfib.surjective hn x
    have : (n • 𝟙 X).comap (t*s) = 1 := by rw [map_mul, et, es, Units.mul_inv]
    exact congrArg (Fn.eval y) this
  exact hne (Line.pic_eq_zero.mpr ⟨_,ht,IsUnit.of_mul_eq_one _ g⟩)

lemma sum_fiber_zero [X.ProperConnected] (hx : Detect X)
    (hn : (n:F) ≠ 0) (hfib : Fibers X r n)
    (hd : ∀ L : Line X, Descends n L)
    {L : Line X} (hne : L.pic ≠ 0)
    (u : X.Fnˣ) (hu : u.val ∈ (L.pull (n • 𝟙 X)).sects)
    (y : X (.self F)) [Fintype {x // n • x = y}] :
    ∑ x : {x // n • x = y}, u.val x.val = 0 := by
  obtain ⟨a,ha,x,hx⟩ := noninvariant hx hn hfib hd hne u hu
  let c := (translate (ofValue a)).comap u.val * u⁻¹.val
  have hc := Line.mul_mem (deck_translate_mem_line hu a ha) (Line.inv_mem hu)
  rw [add_neg_cancel, Line.mem_zero] at hc
  have eq (z : X (.self F)) : c x * u.val z = u.val (z+a) := by
    rw [show c x = c z from reg_const hc x z]
    unfold c
    rw [Fn.mul_apply]
    rw [mul_assoc, mul_comm _ (u.val z), eval_mul_inv, mul_one,
      Hom.comap_apply, deck_translate_apply]
  have hne : c x ≠ 1 := fun e => hx ((eq x).symm.trans (by rw [e,one_mul]))
  let e : {x // n • x = y} ≃ {x // n • x = y} := {
    toFun z := ⟨z.val+a, by rw [smul_add, z.property, ha, add_zero]⟩
    invFun z := ⟨z.val-a, by rw [smul_sub, z.property, ha, sub_zero]⟩
    left_inv z := Subtype.ext (add_sub_cancel_right ..)
    right_inv z := Subtype.ext (sub_add_cancel ..)
  }
  by_contra h
  apply hne
  apply mul_right_cancel₀ h
  rw [one_mul, Finset.mul_sum]
  exact Fintype.sum_equiv e _ _ fun z => eq z.val

theorem deckFacts [X.ProperConnected] (hx : Detect X)
    (hfib : ∀ {n : ℤ}, (n:F) ≠ 0 → Fibers X r n)
    (hd : ∀ {n : ℤ}, (n:F) ≠ 0 → ∀ L : Line X, Descends n L) :
    DeckFacts X r where
  injective {n} hn {f g} h L s t e := by
    apply Subtype.ext
    apply hx.line s.property t.property
    intro x
    obtain ⟨y,rfl⟩ := (hfib hn).surjective hn x
    change s.val ((n • 𝟙 X) y) = t.val ((n • 𝟙 X) y)
    rw [← h]
    exact congrArg (fun v => v.val (g y)) e
  invariant {n} hn {f g} h h' {L s} hs hi := by
    have hmem : g.comap s ∈ (L.pull (n • 𝟙 X)).sects := by
      rw [← h, Line.pull_comp]
      exact Line.comap_mem _ _ hs
    obtain ⟨t,ht,e⟩ := hd hn L hmem (by
      intro x y e
      apply hi (g x) (g y)
      change (g ≫ f) x = (g ≫ f) y
      rw [h]
      exact e)
    refine ⟨t,ht,hx.line (Line.comap_mem _ _ ht) hs ?_⟩
    intro x
    obtain ⟨y,rfl⟩ := (hfib hn).surjective hn x
    change f.comap t ((n • 𝟙 X) y) = s ((n • 𝟙 X) y)
    rw [← h']
    rw [← h] at e
    exact congrArg (Fn.eval (f y)) e
  matrix {n} hn {I J} _ _ _ _ hI hJ H L hL u hu hu' y z hi hz := by
    intro A
    let := (hfib hn).finite hn y
    let := Fintype.ofFinite {x // n • x = y}
    have hc : Nat.card {x // n • x = y} = Fintype.card J := by
      exact_mod_cast ((hfib hn y).trans hJ.symm)
    let e : J ≃ {x // n • x = y} :=
      Equiv.ofBijective (fun j => ⟨z j,hz j⟩) ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ he => hi (congrArg Subtype.val he),
          by rw [← hc,Nat.card_eq_fintype_card]⟩)
    let v := fun i => (hu' i).unit
    let B : Matrix I J F := Matrix.of fun i j =>
      (Fintype.card J : F)⁻¹ * (v i)⁻¹.val (z j)
    suffices h : B * A = 1 from ⟨B,h,
      (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by omega)).mp h⟩
    ext i k
    let w := (v i)⁻¹ * v k
    rw [Matrix.mul_apply]
    change ∑ j : J, (Fintype.card J : F)⁻¹ * (v i)⁻¹.val (z j) * (v k).val (z j) = _
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    change (Fintype.card J : F)⁻¹ * ∑ j : J, w.val (z j) = _
    by_cases hik : i = k
    · subst k
      rw [show w = 1 from inv_mul_cancel _, Matrix.one_apply_eq]
      change (Fintype.card J : F)⁻¹ * ∑ _j : J, (1:F) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← hc]
      exact inv_mul_cancel₀ ((hfib hn).card_ne hn y)
    · have hpic : (L i - L k).pic ≠ 0 := by
        rw [map_sub]
        exact sub_ne_zero.mpr fun he => hik (hL he)
      have hw : w.val ∈ ((L i - L k).pull (n • 𝟙 X)).sects := by
        have g := Line.mul_mem (Line.inv_mem (u := v i) (hu i)) (hu k)
        rw [neg_sub, sub_add_sub_cancel] at g
        exact g
      have h : ∑ j, w.val (z j) = 0 :=
        (e.sum_comp (fun x => w.val x.val)).trans (sum_fiber_zero hx hn (hfib hn) (hd hn)
          hpic w hw y)
      rw [h, mul_zero, Matrix.one_apply_ne hik]


lemma Descends.of_retract {Y : Space F} [Y.Group]
    (hd : ∀ L : Line X, Descends n L)
    (i : Y ⟶ X) (p : X ⟶ Y) (h : i ≫ p = 𝟙 Y)
    (hi : i ≫ (n • 𝟙 X) = (n • 𝟙 Y) ≫ i)
    (hp : (n • 𝟙 X) ≫ p = p ≫ (n • 𝟙 Y))
    (L : Line Y) : Descends n L := by
  intro s hs hsinv
  have hmem : p.comap s ∈ ((L.pull p).pull (n • 𝟙 X)).sects := by
    rw [← Line.pull_comp, hp, Line.pull_comp]
    exact Line.comap_mem _ _ hs
  obtain ⟨t,ht,e⟩ := hd _ hmem (by
    intro x y hxy
    apply hsinv (p x) (p y)
    change (p ≫ (n • 𝟙 Y)) x = (p ≫ (n • 𝟙 Y)) y
    rw [← hp]
    exact congrArg (fun v => p v) hxy)
  refine ⟨i.comap t, ?_, ?_⟩
  · have hh := Line.comap_mem _ i ht
    rw [← Line.pull_comp, h, Line.pull_id] at hh
    exact hh
  · change ((n • 𝟙 Y) ≫ i).comap t = _
    rw [← hi]
    change i.comap ((n • 𝟙 X).comap t) = _
    rw [e]
    change (i ≫ p).comap s = _
    rw [h]
    rfl

end OAI.NumberTheory.BSD.RADCOM.UnaryAux
