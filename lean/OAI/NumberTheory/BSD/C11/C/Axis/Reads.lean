module
public import OAI.NumberTheory.BSD.C11.C.Ratio
public import OAI.NumberTheory.BSD.Cat.Conj

/-!
# Reading fractions in frames

A ratio of sections can be used to transport between evaluated lines.
`Reads` links such a fraction to an operator on `W` when frames are given.
Composition needs only multiply raw values, and equality can be checked
by cross multiplication.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Axis

open ShaFiniteness Stage AG Function

variable {S : LexChart} {C : Stage} {W : C.Obj}
variable {K L M : Line S.X}

structure ReadsAt (F : LexMod S C)
    (g : F.sec L ≅ₒ W) (h : F.sec M ≅ₒ W)
    (K : Line S.X) (n d : Val S.X) (e : W.End) : Prop where
  num : (M - K).Section n
  den : (L - K).Section d
  eqn (x : F.sec K) : e (g (F.hom (Line.hom den) x)) = h (F.hom (Line.hom num) x)

def Reads (F : LexMod S C)
    (g : F.sec L ≅ₒ W) (h : F.sec M ≅ₒ W)
    (n d : Val S.X) (e : W.End) : Prop :=
  ∃ K, F.RegularUnit (L - K) d ∧ ReadsAt F g h K n d e

namespace Reads

variable {F : LexMod S C} {g : F.sec L ≅ₒ W} {h : F.sec M ≅ₒ W}
variable {n n' d d' : Val S.X} {e e' : W.End} {K' : Line S.X}

private lemma sec_aux (hd : (L - K).Section d) (hd' : (K - K').Section d') :
    (L - K').Section (d * d') := by
  rw [← sub_add_sub_cancel L K]; exact hd.mul hd'

private lemma ru_aux (hd : F.RegularUnit (L - K) d) (hd' : F.RegularUnit (K - K') d') :
    F.RegularUnit (L - K') (d * d') := by
  rw [← sub_add_sub_cancel L K]; exact hd.mul hd'

private lemma mul_aux (hd : (L - K).Section d) (hd' : (K - K').Section d') (x) :
    F.hom (Line.hom (sec_aux hd hd')) x =
      F.hom (Line.hom hd) (F.hom (Line.hom hd') x) := by
  rw [← Obj.Hom.comp_apply, ← F.hom_comp]
  have hh : Line.hom (sec_aux hd hd') = (Line.hom hd).comp (Line.hom hd') := by
    apply VB.Hom.mat_injective
    simp [Line.m₁_mul]
  rw [hh]

private lemma extend (he : ReadsAt F g h K n d e) (hd' : (K - K').Section d') :
    ReadsAt F g h K' (n * d') (d * d') e where
  num := sec_aux he.num hd'
  den := sec_aux he.den hd'
  eqn x := by rw [mul_aux he.den hd', mul_aux he.num hd', he.eqn]

private lemma unique_aux (hd : F.RegularUnit (L - K) d)
    (he : ReadsAt F g h K n d e) (he' : ReadsAt F g h K n d e') :
    e = e' := by
  ext x
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨x, rfl⟩ := hd.line_bijective.surjective x
  rw [he.eqn, he'.eqn]

lemma eq (he : Reads F g h n d e) (he' : Reads F g h n' d' e')
    (eq : n * d' = n' * d) :
    e = e' := by
  obtain ⟨K, hd, he⟩ := he
  obtain ⟨K', hd', he'⟩ := he'
  let J := K + K' - L
  have hdj : F.RegularUnit (K - J) d' := by
    rwa [show K - J = L - K' by dsimp [J]; abel]
  refine unique_aux (ru_aux hd hdj) (extend he hdj.isSection) ?_
  rw [eq, mul_comm d d']
  refine extend he' ?_
  rw [show K' - J = L - K by dsimp [J]; abel]
  exact hd.isSection

lemma unique (he : Reads F g h n d e) (he' : Reads F g h n d e') : e = e' :=
  he.eq he' rfl

private lemma ex_aux (g : F.sec L ≅ₒ W) (h : F.sec M ≅ₒ W)
    (hn : (M - K).Section n) (hd : F.RegularUnit (L - K) d) :
    ∃ e, ReadsAt F g h K n d e := by
  let i := (Obj.Iso.trans ⟨_, hd.line_bijective⟩ g)
  refine ⟨h.hom.comp ((F.hom (Line.hom hn)).comp i.symm.hom), hn, hd.isSection, fun x => ?_⟩
  change h (F.hom (Line.hom hn) (i.symm (i x))) = _
  rw [i.symm_apply_apply]

lemma exists_reads (g : F.sec L ≅ₒ W) (h : F.sec M ≅ₒ W)
    (hn : (M - K).Section n) (hd : F.RegularUnit (L - K) d) :
    ∃ e, Reads F g h n d e := by
  obtain ⟨e, he⟩ := ex_aux g h hn hd
  exact ⟨e, K, hd, he⟩

lemma cross (he : Reads F g h n d e)
    (hn : (M - K).Section n') (hd : F.RegularUnit (L - K) d')
    (eq : n * d' = n' * d) :
    Reads F g h n' d' e := by
  obtain ⟨e', he'⟩ := exists_reads g h hn hd
  rwa [he.eq he' eq]

lemma eqn (he : Reads F g h n d e)
    (hn : (M - K).Section n) (hd : F.RegularUnit (L - K) d) (x : F.sec K) :
    e (g (F.hom (Line.hom hd.isSection) x)) = h (F.hom (Line.hom hn) x) := by
  obtain ⟨e', he'⟩ := ex_aux g h hn hd
  rw [he.unique ⟨K, hd, he'⟩]
  exact he'.eqn x

private lemma at_mul {N : Line S.X} {f : F.sec N ≅ₒ W}
    (he : ReadsAt F g h K n d e) (he' : ReadsAt F f g K d d' e') :
    ReadsAt F f h K n d' (e * e') where
  num := he.num
  den := he'.den
  eqn x := by
    change e (e' _) = _
    rw [he'.eqn, he.eqn]

lemma mul {N : Line S.X} {f : F.sec N ≅ₒ W}
    (he : Reads F g h n d e) (he' : Reads F f g n' d' e') :
    Reads F f h (n * n') (d * d') (e * e') := by
  obtain ⟨K, hd, he⟩ := he
  obtain ⟨K', hd', he'⟩ := he'
  let J := K + K' - L
  have hdj : F.RegularUnit (K' - J) d := by
    rwa [show K' - J = L - K by dsimp [J]; abel]
  have hnj : (K - J).Section n' := by
    rw [show K - J = L - K' by dsimp [J]; abel]
    exact he'.num
  rw [mul_comm d d']
  refine ⟨J, ru_aux hd' hdj, at_mul (extend he hnj) ?_⟩
  rw [mul_comm d n']
  exact extend he' hdj.isSection

lemma choose_frame (g : F.sec L ≅ₒ W)
    (hn : F.RegularUnit (M - K) n) (hd : F.RegularUnit (L - K) d)
    (he : Bijective e) :
    ∃ h : F.sec M ≅ₒ W, Reads F g h n d e := by
  let i : _ ≅ₒ _ := ⟨_, hn.line_bijective⟩
  refine ⟨i.symm.trans ((Obj.Iso.trans ⟨_, hd.line_bijective⟩ g).trans ⟨_, he⟩),
    K, hd, hn.isSection, hd.isSection, fun x => ?_⟩
  change _ = e (g (F.hom _ (i.symm (i x))))
  rw [i.symm_apply_apply]

private lemma ratio_aux (g : F.sec L ≅ₒ W)
    (hd : F.RegularUnit (L - K) d) (hn : (L - K).Section n) :
    Reads F g g n d (g.conj (F.ratio n d L.vb)) := by
  refine ⟨K, hd, hn, hd.isSection, fun x => ?_⟩
  rw [Obj.Iso.conj_apply_apply, g.symm_apply_apply, ← Obj.Hom.comp_apply,
    hd.ratio_comp_line hn]

lemma ratio (g : F.sec L ≅ₒ W)
    (hd : F.RegularUnit K d) (hn : K.Section n) :
    Reads F g g n d (g.conj (F.ratio n d L.vb)) :=
  ratio_aux (K := L - K) g (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel])

lemma self (g : F.sec L ≅ₒ W)
    (hd : F.RegularUnit K d) :
    Reads F g g d d 1 := by
  simpa only [hd.ratio_self, map_one] using ratio g hd hd.isSection

lemma intertwine_ratio (he : Reads F g h n d e)
    (hd : F.RegularUnit K d') (hn : K.Section n') :
    h.conj (F.ratio n' d' M.vb) * e = e * g.conj (F.ratio n' d' L.vb) :=
  ((ratio h hd hn).mul he).eq (he.mul (ratio g hd hn)) (by rw [mul_comm n' n, mul_comm d' d])

lemma naturality (he : Reads F g h n d e) (a : F.Hom F) :
    h.conj (a.on M.vb) * e = e * g.conj (a.on L.vb) := by
  obtain ⟨K, hd, he⟩ := he
  have nat {V : VB S.X} (f : K.vb ⟶ᵥ V) (x) :
      a.on V (F.hom f x) = F.hom f (a.on _ x) :=
    a.naturality_apply (.ofVB _) (.ofVB _) f x
  ext x
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨x, rfl⟩ := hd.line_bijective.surjective x
  change h.conj _ (e _) = e (g.conj _ _)
  rw [he.eqn, Obj.Iso.conj_apply_apply, h.symm_apply_apply, nat,
    Obj.Iso.conj_apply_apply, g.symm_apply_apply, nat, he.eqn]

end Reads

end OAI.NumberTheory.BSD.C11.Axis
