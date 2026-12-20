module

public import OAI.NumberTheory.BSD.C03.Form.Sub
public import OAI.NumberTheory.BSD.C03.Form.Prod

/-!
# Commensurability of forms

`Form.Close` was introduced in `Join` (having a common upper bound). We show
this equivalent to having a common lower bound, hence transitivity. We give
some additional lattice lemmas.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Form

variable {A : AC} {X Y : A.G.Obj}

@[expose] public section

/-- The form induced by a generic quotient with good kernel. -/
def pushQuot (L : A.Form X) (f : X ⟶ₒ Y) (hf : Surjective f)
    (h : L.Good f.ker) : A.Form Y :=
  (L.quot f.ker h).transport (f.quotIso hf rfl)

/-- The form induced by a generic inclusion with good range. -/
def pullSub (M : A.Form Y) (f : X ⟶ₒ Y) (hf : Injective f)
    (h : M.Good f.range) : A.Form X :=
  (M.sub f.range h).transport (f.subIso hf rfl).symm

variable {L : A.Form X} {M : A.Form Y} {f : X ⟶ₒ Y} {Z : A.G.Obj}

theorem pushQuot_integral_iff (hf : Surjective f) (h : L.Good f.ker)
    {N : A.Form Z} {g : Y ⟶ₒ Z} :
    (L.pushQuot f hf h).Integral N g ↔ L.Integral N (g.comp f) := by
  have e : (f.quotIso hf rfl).hom.comp f.ker.proj = f :=
    Hom.ext (f.quotIso_proj hf rfl)
  rw [pushQuot, transport_integral_iff, quot_integral_iff, Hom.assoc, e]

theorem integral_pullSub_iff (hf : Injective f) (h : M.Good f.range)
    {N : A.Form Z} {g : Z ⟶ₒ X} :
    N.Integral (M.pullSub f hf h) g ↔ N.Integral M (f.comp g) := by
  rw [pullSub, integral_transport_iff, integral_sub_iff, Iso.symm_symm]
  rfl

theorem pushQuot_le_iff (hf : Surjective f) (h : L.Good f.ker) :
    L.pushQuot f hf h ≤ M ↔ L.Integral M f :=
  pushQuot_integral_iff (g := Y.id) hf h

theorem le_pullSub_iff (hf : Injective f) (h : M.Good f.range) :
    L ≤ M.pullSub f hf h ↔ L.Integral M f :=
  integral_pullSub_iff (g := X.id) hf h

theorem integral_pushQuot (L : A.Form X) (f : X ⟶ₒ Y) (hf : Surjective f) (h : L.Good f.ker) :
    L.Integral (L.pushQuot f hf h) f :=
  (pushQuot_le_iff hf h).mp le_rfl

theorem integral_pullSub (M : A.Form Y) (f : X ⟶ₒ Y) (hf : Injective f) (h : M.Good f.range) :
    (M.pullSub f hf h).Integral M f :=
  (le_pullSub_iff hf h).mp le_rfl

@[simp] theorem mass_pushQuot (L : A.Form X) (f : X ⟶ₒ Y) (hf : Surjective f) (h : L.Good f.ker) :
    (L.pushQuot f hf h).mass = L.mass - L.price f.ker := by
  rw [pushQuot, mass_transport, mass_quot]

@[simp] theorem mass_pullSub (M : A.Form Y) (f : X ⟶ₒ Y) (hf : Injective f) (h : M.Good f.range) :
    (M.pullSub f hf h).mass = M.price f.range := by
  rw [pullSub, mass_transport, mass_sub]

namespace Close

theorem of_lower {L M K : A.Form X} (hl : K ≤ L) (hm : K ≤ M) : L.Close M := by
  let p := X.id.desc X.id
  have ep (x y : X) : p (x,y) = x + y := rfl
  have hp : Surjective p := fun x => ⟨(x,0), add_zero x⟩
  have h : (L.prod M).Good p.ker := by
    let g := X.id.prod (-X.id)
    have hi : K.Integral (L.prod M) g :=
      (le_def.mp hl).prod (le_def.mp hm).neg
    have e : p.ker = g.range := by
      ext ⟨x,y⟩
      rw [Hom.mem_ker, Hom.mem_range, ep]
      constructor
      · intro h
        exact ⟨x, Prod.ext rfl (neg_eq_of_add_eq_zero_right h)⟩
      · rintro ⟨z, e⟩
        exact (congrArg p e).symm.trans (add_neg_cancel z)
    exact e.symm ▸ hi.good_range
  have k := (L.prod M).integral_pushQuot p hp h
  rw [prod_integral_iff,
      show p.comp (X.inl X) = X.id from Hom.ext fun x => add_zero x,
      show p.comp (X.inr X) = X.id from Hom.ext fun x => zero_add x] at k
  exact ⟨_, k.1, k.2⟩

theorem trans {L M N : A.Form X} (h : L.Close M) (k : M.Close N) : L.Close N := by
  obtain ⟨_,hl,hm⟩ := h
  obtain ⟨_,hm',hn⟩ := k
  obtain ⟨_,a,b⟩ := of_lower hm hm'
  exact ⟨_, hl.trans a, hn.trans b⟩

theorem iff_lower {L M : A.Form X} :
    L.Close M ↔ ∃ K, K ≤ L ∧ K ≤ M :=
  ⟨fun h => ⟨_, h.meet_le_left, h.meet_le_right⟩,
   fun ⟨_,hl,hm⟩ => of_lower hl hm⟩

end Close

theorem le_meet {L M K : A.Form X} (hl : K ≤ L) (hm : K ≤ M) : K ≤ L.meet M :=
  (Close.of_lower hl hm).le_meet_iff.mpr ⟨hl,hm⟩

namespace Close

section

variable {A' : AC} {Y : A'.G.Obj} {L M : A.Form X}

theorem map {F : A.Form X → A'.Form Y} (h : L.Close M) (hf : Monotone F) :
    (F L).Close (F M) :=
  let ⟨_,hl,hm⟩ := h
  ⟨_,hf hl,hf hm⟩

theorem map_meet (h : L.Close M) (e : A.Form X ≃o A'.Form Y) :
    e (L.meet M) = (e L).meet (e M) := by
  apply eq_of_forall_le_iff
  intro N
  obtain ⟨N,rfl⟩ := e.surjective N
  rw [(h.map e.monotone).le_meet_iff, e.le_iff_le, e.le_iff_le, e.le_iff_le, h.le_meet_iff]

theorem map_join (h : L.Close M) (e : A.Form X ≃o A'.Form Y) :
    e (L.join M) = (e L).join (e M) := by
  apply eq_of_forall_ge_iff
  intro N
  obtain ⟨N,rfl⟩ := e.surjective N
  rw [(h.map e.monotone).join_le_iff, e.le_iff_le, e.le_iff_le, e.le_iff_le, h.join_le_iff]

end

variable {L M : A.Form X} (h : L.Close M)
include h

theorem meet_comm : L.meet M = M.meet L :=
  le_antisymm (le_meet h.meet_le_right h.meet_le_left)
    (le_meet h.symm.meet_le_right h.symm.meet_le_left)

theorem join_comm : L.join M = M.join L :=
  le_antisymm (join_le h.symm.le_join_right h.symm.le_join_left)
    (join_le h.le_join_right h.le_join_left)

theorem meet_mono {L' M' : A.Form X} (hl : L ≤ L') (hm : M ≤ M') :
    L.meet M ≤ L'.meet M' :=
  le_meet (h.meet_le_left.trans hl) (h.meet_le_right.trans hm)

theorem join_mono {L' M' : A.Form X} (hl : L' ≤ L) (hm : M' ≤ M) :
    L'.join M' ≤ L.join M :=
  join_le (hl.trans h.le_join_left) (hm.trans h.le_join_right)

theorem transport (e : X ≅ₒ Y) : (L.transport e).Close (M.transport e) :=
  h.map (transportOrderIso e).monotone

theorem transport_meet (e : X ≅ₒ Y) :
    (L.meet M).transport e = (L.transport e).meet (M.transport e) :=
  h.map_meet (transportOrderIso e)

theorem transport_join (e : X ≅ₒ Y) :
    (L.join M).transport e = (L.transport e).join (M.transport e) :=
  h.map_join (transportOrderIso e)

theorem prod {P Q : A.Form Y} (k : P.Close Q) :
    (L.prod P).Close (M.prod Q) :=
  let ⟨_,hl,hm⟩ := h
  let ⟨_,hp,hq⟩ := k
  ⟨_, prod_mono hl hp, prod_mono hm hq⟩

variable {U : X.Cut}

theorem sub {hl : L.Good U} {hm : M.Good U} :
    (L.sub U hl).Close (M.sub U hm) :=
  let ⟨K,hL,hM⟩ := h
  ⟨K.sub U ((good_iff_of_le hL).mp hl), sub_mono hL, sub_mono hM⟩

theorem quot {hl : L.Good U} {hm : M.Good U} :
    (L.quot U hl).Close (M.quot U hm) :=
  let ⟨K,hL,hM⟩ := h
  ⟨K.quot U ((good_iff_of_le hL).mp hl), quot_mono hL, quot_mono hM⟩

theorem sub_meet {hk : (L.meet M).Good U} {hl : L.Good U} {hm : M.Good U} :
    (L.meet M).sub U hk = (L.sub U hl).meet (M.sub U hm) := by
  apply eq_of_forall_le_iff
  intro N
  rw [h.sub.le_meet_iff, le_sub_iff, le_sub_iff, le_sub_iff, h.integral_meet_iff]

theorem quot_join {hk : (L.join M).Good U} {hl : L.Good U} {hm : M.Good U} :
    (L.join M).quot U hk = (L.quot U hl).join (M.quot U hm) := by
  apply eq_of_forall_ge_iff
  intro N
  rw [h.quot.join_le_iff, quot_le_iff, quot_le_iff, quot_le_iff, h.join_integral_iff]

/-- Prices are supermodular also in the lattice of forms. -/
theorem price_super (U : X.Cut) :
    L.price U + M.price U ≤ (L.meet M).price U + (L.join M).price U := by
  have em := h.good_iff (U := U)
  have elo := good_iff_of_le (U := U) h.meet_le_left
  have ehi := good_iff_of_le (U := U) h.le_join_left
  by_cases hl : L.Good U
  · have hm := em.mp hl
    rw [← L.mass_sub _ hl, ← M.mass_sub _ hm,
        ← mass_sub _ _ (elo.mpr hl), ← mass_sub _ _ (ehi.mp hl),
        h.sub_meet (hl := hl) (hm := hm), ← h.sub.mass_val]
    exact add_le_add le_rfl
      (mass_mono (join_le (sub_mono h.le_join_left) (sub_mono h.le_join_right)))
  · rw [price_of_not_good _ hl, price_of_not_good _ (mt em.mpr hl),
        price_of_not_good _ (mt elo.mp hl), price_of_not_good _ (mt ehi.mpr hl)]

end Close

section comparable

variable {L M : A.Form X}

theorem meet_eq_left (h : L ≤ M) : L.meet M = L :=
  le_antisymm (Close.of_le h).meet_le_left (le_meet le_rfl h)

theorem meet_eq_right (h : M ≤ L) : L.meet M = M :=
  le_antisymm (Close.of_le h).symm.meet_le_right (le_meet h le_rfl)

theorem join_eq_left (h : M ≤ L) : L.join M = L :=
  le_antisymm (join_le le_rfl h) (Close.of_le h).symm.le_join_left

theorem join_eq_right (h : L ≤ M) : L.join M = M :=
  le_antisymm (join_le h le_rfl) (Close.of_le h).le_join_right

@[simp] theorem meet_self (L : A.Form X) : L.meet L = L :=
  meet_eq_left le_rfl

@[simp] theorem join_self (L : A.Form X) : L.join L = L :=
  join_eq_left le_rfl

end comparable

end
end OAI.NumberTheory.BSD.AC.Form
