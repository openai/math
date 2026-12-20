module

public import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Projectors and splitting in Stage

`f.IsProj U`: the endomorphism `f` projects onto `U`, i.e. is idempotent and
has range `U`. Equivalently maps into `U` and restricts to the identity there.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom
open HeckeWeil.AR Function

variable {C : Stage} {X Y : C.Obj}

/-- A projection onto a cut. -/
structure IsProj (f : X ⟶ₒ X) (U : X.Cut) : Prop where
  sq : f * f = f
  range : f.range = U

namespace IsProj

variable {f g : X ⟶ₒ X} {U V : X.Cut}

theorem mem (hf : f.IsProj U) (x : X) : f x ∈ U :=
  hf.range ▸ f.range_mem x

theorem fix (hf : f.IsProj U) {x : X} (hx : x ∈ U) : f x = x := by
  rw [← hf.range, mem_range] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [← mul_apply, hf.sq]

theorem iff : f.IsProj U ↔ (∀ x, f x ∈ U) ∧ ∀ ⦃x⦄, x ∈ U → f x = x := by
  refine ⟨fun h => ⟨h.mem, @h.fix⟩, ?_⟩
  rintro ⟨hmem,hfix⟩
  refine ⟨Hom.ext fun x => hfix (hmem x), le_antisymm ?_ ?_⟩
  · exact map_le.mpr fun x _ => hmem x
  · exact fun _ hx => mem_range.mpr ⟨_, hfix hx⟩

theorem mem_iff (hf : f.IsProj U) {x : X} : x ∈ U ↔ f x = x :=
  ⟨hf.fix, fun e => by rw [← e]; exact hf.mem x⟩

theorem map_le (hf : f.IsProj U) (V : X.Cut) : f.map V ≤ U :=
  hf.range ▸ f.map_le_range V

theorem stable (hf : f.IsProj U) : f.Stable U :=
  hf.map_le U

theorem map_eq_inf (hf : f.IsProj U) (hV : f.Stable V) :
    f.map V = V ⊓ U := by
  rw [Hom.map_eq_inf hf.sq hV, hf.range]

theorem map_of_le (hf : f.IsProj U) (hV : V ≤ U) : f.map V = V := by
  have hs : f.Stable V :=
    Hom.map_le.mpr fun _ hx => by rw [hf.fix (hV hx)]; exact hx
  rw [hf.map_eq_inf hs, inf_eq_left.mpr hV]

theorem map (hf : f.IsProj U) : f.map U = U :=
  hf.map_of_le le_rfl

theorem rk (hf : f.IsProj U) : f.rk = len U :=
  congrArg len hf.range

theorem comp_incl (hf : f.IsProj U) : f.comp U.incl = U.incl :=
  Hom.ext fun x => hf.fix (U.incl_mem x)

theorem iff_range_comp_incl :
    f.IsProj U ↔ f.range ≤ U ∧ f.comp U.incl = U.incl := by
  rw [iff, DFunLike.ext_iff]
  constructor
  · rintro ⟨hm,hf⟩
    exact ⟨Hom.map_le.mpr fun x _ => hm x, fun x => hf (U.incl_mem x)⟩
  · rintro ⟨hm,hf⟩
    exact ⟨fun x => hm (f.range_mem x), fun x hx => hf ⟨x,hx⟩⟩

theorem comp_eq (hf : f.IsProj U) {k : Y ⟶ₒ X} (hk : k.range ≤ U) :
    f.comp k = k :=
  Hom.ext fun y => hf.fix (hk (k.range_mem y))

theorem comp_eq_iff (hf : f.IsProj U) (k : Y ⟶ₒ X) :
    f.comp k = k ↔ k.range ≤ U :=
  ⟨fun h => h ▸ (comp_map f k ⊤).trans_le (hf.map_le _), hf.comp_eq⟩

theorem mul_eq_right (hf : f.IsProj U) (hg : g.IsProj V) (hVU : V ≤ U) :
    f * g = g :=
  hf.comp_eq (hg.range.trans_le hVU)

theorem mul_eq_right_iff (hf : f.IsProj U) (hg : g.IsProj V) :
    f * g = g ↔ V ≤ U := by
  change f.comp g = g ↔ _
  rw [hf.comp_eq_iff, hg.range]

theorem zero : (0 : X ⟶ₒ X).IsProj ⊥ :=
  ⟨zero_mul _, zero_map _⟩

theorem one : (1 : X ⟶ₒ X).IsProj ⊤ :=
  ⟨one_mul _, one_map _⟩

theorem one_sub (hf : f.IsProj U) : (1 - f).IsProj f.ker := by
  constructor
  · rw [mul_sub, sub_mul, sub_mul, hf.sq, one_mul, one_mul, sub_self, sub_zero, mul_one]
  · apply le_antisymm
    · have e : f.map (1 - f).range = ⊥ := by
        rw [← map_top, ← mul_map, mul_sub, mul_one, hf.sq, sub_self, zero_map]
      exact (f.gc _ _).mp e.le
    · intro x hx
      exact mem_range.mpr ⟨x, by rw [sub_apply, one_apply, mem_ker.mp hx, sub_zero]⟩

theorem ker_one_sub (hf : f.IsProj U) : (1 - f).ker = U := by
  rw [← hf.one_sub.one_sub.range, sub_sub_cancel, hf.range]

theorem inf_ker (hf : f.IsProj U) : U ⊓ f.ker = ⊥ :=
  le_bot_iff.mp fun _ hx =>
    Cut.mem_bot.mpr ((hf.fix hx.1).symm.trans (mem_ker.mp hx.2))

theorem split (hf : f.IsProj U) (hs : f.Stable V) :
    (V ⊓ U) ⊔ (V ⊓ f.ker) = V := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro x hx
  have hfx := hs.mem hx
  exact Cut.mem_sup.mpr ⟨f x, ⟨hfx, hf.mem x⟩, x - f x,
    ⟨V.sub_mem hx hfx, hf.one_sub.mem x⟩, add_sub_cancel ..⟩

theorem sup_ker (hf : f.IsProj U) : U ⊔ f.ker = ⊤ := by
  simpa using hf.split Stable.top

theorem isCompl (hf : f.IsProj U) : IsCompl U f.ker :=
  ⟨disjoint_iff.mpr hf.inf_ker, codisjoint_iff.mpr hf.sup_ker⟩

theorem comap_eq (hf : f.IsProj U) (V : X.Cut) :
    f.comap V = (U ⊓ V) ⊔ f.ker := by
  calc
    _ = f.comap (f.map (U ⊓ V)) := by
      rw [hf.map_of_le inf_le_left, comap_inf, top_le_iff.mp ((f.gc _ _).mp hf.range.le),
        top_inf_eq]
    _ = _ := by rw [comap_map, sup_comm]

theorem mul_of_stable (hf : f.IsProj U) (hg : g.IsProj V) (hs : f.Stable V) :
    (f * g).IsProj (U ⊓ V) :=
  iff.mpr ⟨fun x => ⟨hf.mem _, hs.mem (hg.mem x)⟩,
    fun x hx => by rw [mul_apply, hg.fix hx.2, hf.fix hx.1]⟩

theorem mul_of_commute (hf : f.IsProj U) (hg : g.IsProj V) (h : Commute f g) :
    (f * g).IsProj (U ⊓ V) := by
  apply hf.mul_of_stable hg
  unfold Stable
  rw [← hg.range, ← map_top, ← mul_map, h.eq, mul_map]
  exact g.map_mono le_top

theorem mul_of_le (hf : f.IsProj U) (hg : g.IsProj V) (h : U ≤ V) :
    (f * g).IsProj U :=
  iff.mpr ⟨fun _ => hf.mem _, fun _ hx =>
    by rw [mul_apply, hg.fix (h hx), hf.fix hx]⟩

theorem mul_eq_zero_iff (hg : g.IsProj V) :
    f * g = 0 ↔ V ≤ f.ker := by
  rw [← hg.range, DFunLike.ext_iff]
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := mem_range.mp hy
    exact h x
  · exact fun h x => h (g.range_mem x)

/-- Projecting onto a sum, given one compatibility. -/
theorem sup (hf : f.IsProj U) (hg : g.IsProj V) (hs : f.Stable V) :
    (f + g - g * f).IsProj (U ⊔ V) := by
  rw [iff]
  constructor
  · intro x
    exact (U ⊔ V).sub_mem ((U ⊔ V).add_mem (le_sup_left (a := U) (b := V) (hf.mem x))
      (le_sup_right (a := U) (b := V) (hg.mem x)))
      (le_sup_right (a := U) (b := V) (hg.mem _))
  · intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Cut.mem_sup.mp hx
    rw [map_add]
    congr 1
    · rw [sub_apply, add_apply, mul_apply, hf.fix hy, add_sub_cancel_right]
    · rw [sub_apply, add_apply, mul_apply, hg.fix hz, hg.fix (hs.mem hz), add_sub_cancel_left]

theorem add_of_orth (hf : f.IsProj U) (hg : g.IsProj V)
    (h : f * g = 0) (h' : g * f = 0) :
    (f + g).IsProj (U ⊔ V) := by
  rw [← sub_zero (f + g), ← h']
  apply hf.sup hg
  exact (f.gc _ _).mpr ((hg.mul_eq_zero_iff.mp h).trans (ker_le_comap _ _))

theorem eq_of_ker (hf : f.IsProj U) (hg : g.IsProj U) (h : f.ker ≤ g.ker) :
    f = g := by
  have e : g * (1 - f) = 0 := hf.one_sub.mul_eq_zero_iff.mpr h
  rw [mul_sub, mul_one, hg.mul_eq_right hf le_rfl, sub_eq_zero] at e
  exact e.symm

/-- Idempotence and range control from a splitting. -/
theorem of_comp {i : Y ⟶ₒ X} {r : X ⟶ₒ Y} (h : r.comp i = Y.id) :
    (i.comp r).IsProj i.range := by
  rw [iff]
  refine ⟨fun _ => i.range_mem _, ?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := mem_range.mp hx
  rw [comp_apply, ← comp_apply (f := i), h, id_apply]

/-- Split epi onto the cut. -/
def toSub (hf : f.IsProj U) : X ⟶ₒ U.sub :=
  f.restrict U hf.range.le

@[simp] theorem incl_toSub (hf : f.IsProj U) : U.incl.comp hf.toSub = f := rfl

@[simp] theorem toSub_incl (hf : f.IsProj U) : hf.toSub.comp U.incl = U.sub.id :=
  Hom.ext fun x => U.incl_injective (hf.fix (U.incl_mem x))

theorem exists_of_isCompl {V : X.Cut} (h : IsCompl U V) :
    ∃ f : X ⟶ₒ X, f.IsProj U ∧ f.ker = V := by
  have split (x : X) : ∃ y ∈ U, x - y ∈ V := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Cut.mem_sup.mp (show x ∈ U ⊔ V by rw [h.sup_eq_top]; trivial)
    exact ⟨y,hy,by rwa [add_sub_cancel_left]⟩
  let r (x : X) := (split x).choose
  have graph (x y : X) : y ∈ U ∧ x - y ∈ V ↔ r x = y := by
    refine ⟨fun ⟨hy,hxy⟩ => ?_, by rintro rfl; exact (split x).choose_spec⟩
    rw [← sub_eq_zero, ← Cut.mem_bot, ← h.inf_eq_bot]
    refine ⟨U.sub_mem (split x).choose_spec.1 hy, ?_⟩
    have := V.sub_mem hxy (split x).choose_spec.2
    rwa [sub_sub_sub_cancel_left] at this
  have ok : IsHom X X r :=
    ((U.isCut.comp (IsHom.snd X X)).and
      (V.isCut.comp ((IsHom.fst X X).sub (IsHom.snd X X)))).congr fun _ => graph _ _
  refine ⟨⟨r,ok⟩, iff.mpr ⟨fun x => (split x).choose_spec.1, fun x hx =>
    (graph _ _).mp ⟨hx, by rw [sub_self]; exact V.zero_mem⟩⟩, ?_⟩
  ext x
  change r x = 0 ↔ _
  rw [← graph, sub_zero, and_iff_right U.zero_mem]

end IsProj

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y : C.Obj}

namespace Hom.IsProj

variable {U : X.Cut} {U' : Y.Cut} {p : X ⟶ₒ X} {q : Y ⟶ₒ Y}

theorem intertwines_iff (hp : p.IsProj U) (hq : q.IsProj U') (f : X ⟶ₒ Y) :
    f.comp p = q.comp f ↔ f.map U ≤ U' ∧ f.map p.ker ≤ q.ker := by
  rw [DFunLike.ext_iff, Hom.map_le, Hom.map_le]
  constructor
  · intro h
    change ∀ x, f (p x) = q (f x) at h
    constructor
    · intro x hx
      rw [← hp.fix hx, h]
      exact hq.mem _
    · intro x hx
      rw [Hom.mem_ker, ← h, Hom.mem_ker.mp hx, map_zero]
  · rintro ⟨h,k⟩ x
    have e : q (f (x - p x)) = 0 := k (hp.one_sub.mem x)
    rw [map_sub, map_sub, hq.fix (h (hp.mem x)), sub_eq_zero] at e
    exact e.symm

theorem commute_iff (hp : p.IsProj U) (f : X ⟶ₒ X) :
    Commute f p ↔ f.Stable U ∧ f.Stable p.ker :=
  hp.intertwines_iff hp f

theorem stable_iff (hp : p.IsProj U) (S : X.Cut) :
    p.Stable S ↔ (S ⊓ U) ⊔ (S ⊓ p.ker) = S := by
  refine ⟨hp.split, fun h => ?_⟩
  unfold Stable
  nth_rewrite 1 [← h]
  rw [map_sup, hp.map_of_le inf_le_right]
  apply sup_le inf_le_left
  exact (p.gc _ _).mpr (inf_le_right.trans (ker_le_comap _ _))

end Hom.IsProj

namespace Cut

variable (U V : X.Cut)

/-- Projection along a complementary cut. -/
def project (h : IsCompl U V) : X ⟶ₒ X :=
  (Hom.IsProj.exists_of_isCompl h).choose

theorem isProj_project (h : IsCompl U V) : (U.project V h).IsProj U :=
  (Hom.IsProj.exists_of_isCompl h).choose_spec.1

@[simp] theorem range_project (h : IsCompl U V) : (U.project V h).range = U :=
  (isProj_project U V h).range

@[simp] theorem ker_project (h : IsCompl U V) : (U.project V h).ker = V :=
  (Hom.IsProj.exists_of_isCompl h).choose_spec.2

theorem project_eq (h : IsCompl U V) {p : X ⟶ₒ X} (hp : p.IsProj U) (hk : p.ker = V) :
    U.project V h = p :=
  (isProj_project U V h).eq_of_ker hp (by rw [ker_project, hk])

theorem one_sub_project (h : IsCompl U V) :
    1 - U.project V h = V.project U h.symm := by
  symm
  refine project_eq V U h.symm ?_ (isProj_project U V h).ker_one_sub
  simpa only [ker_project] using (isProj_project U V h).one_sub

theorem project_apply_of_mem (h : IsCompl U V) {x : X} (hx : x ∈ U) :
    U.project V h x = x :=
  (isProj_project U V h).fix hx

theorem project_eq_zero (h : IsCompl U V) {x : X} :
    U.project V h x = 0 ↔ x ∈ V := by
  rw [← Hom.mem_ker, ker_project]

theorem project_stable_iff (h : IsCompl U V) (S : X.Cut) :
    (U.project V h).Stable S ↔ (S ⊓ U) ⊔ (S ⊓ V) = S := by
  rw [(isProj_project U V h).stable_iff, ker_project]

variable {U V}

theorem project_intertwines_iff {U' V' : Y.Cut} (h : IsCompl U V) (h' : IsCompl U' V')
    (f : X ⟶ₒ Y) :
    f.comp (U.project V h) = (U'.project V' h').comp f ↔ f.map U ≤ U' ∧ f.map V ≤ V' := by
  rw [(isProj_project U V h).intertwines_iff (isProj_project U' V' h') f,
    ker_project, ker_project]

theorem commute_project_iff (h : IsCompl U V) (f : X ⟶ₒ X) :
    Commute f (U.project V h) ↔ f.Stable U ∧ f.Stable V :=
  project_intertwines_iff h h f

end Cut

theorem Hom.IsProj.project {p : X ⟶ₒ X} {U : X.Cut} (hp : p.IsProj U) :
    U.project p.ker hp.isCompl = p :=
  U.project_eq _ _ hp rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom.IsProj
open HeckeWeil.AR

variable {C : Stage} {X Y : C.Obj} {p q r : X ⟶ₒ X} {U V : X.Cut}

private theorem maps_same {f g : X ⟶ₒ Y} {S : X.Cut} (h : ∀ x ∈ S, f x = g x) :
    f.map S = g.map S := by
  apply le_antisymm
  · exact Hom.map_le.mpr fun x hx => mem_map.mpr ⟨_, hx, (h x hx).symm⟩
  · exact Hom.map_le.mpr fun x hx => mem_map.mpr ⟨_, hx, h x hx⟩

/-- The failure of an intertwining square to commute, measured by rank. -/
theorem rk_intertwining (hp : p.IsProj U) {q : Y ⟶ₒ Y} {V : Y.Cut} (hq : q.IsProj V)
    (f : X ⟶ₒ Y) :
    (f.comp p - q.comp f).rk = gap (f.map U) V + gap (f.map p.ker) q.ker := by
  have left : (f.comp p - q.comp f).map U = (1 - q).map (f.map U) := by
    rw [← comp_map]
    exact maps_same fun x hx => by rw [sub_apply, comp_apply, hp.fix hx]; rfl
  have right : (f.comp p - q.comp f).map p.ker = q.map (f.map p.ker) := by
    rw [← comp_map, ← neg_map (q.comp f)]
    exact maps_same fun x hx => by rw [sub_apply, comp_apply, mem_ker.mp hx, map_zero, zero_sub]; rfl
  rw [rk_eq, ← map_top, ← hp.sup_ker, map_sup, left, right]
  have hd : Disjoint ((1 - q).map (f.map U)) (q.map (f.map p.ker)) :=
    hq.isCompl.disjoint.symm.mono (hq.one_sub.map_le _) (hq.map_le _)
  rw [← zero_add (len _), ← Cut.len_bot, ← hd.eq_bot, len_val, len_map, len_map,
    hq.ker_one_sub]

theorem rk_sub (hp : p.IsProj U) (hq : q.IsProj V) :
    (p - q).rk = gap U V + gap p.ker q.ker := by
  rw [← id_map U, ← id_map p.ker, ← hp.rk_intertwining hq, id_comp, comp_id]

theorem gap_le_rk_sub (hp : p.IsProj U) (hq : q.IsProj V) :
    gap U V ≤ (p - q).rk := by
  rw [hp.rk_sub hq]
  exact le_add_of_nonneg_right (gap_nonneg ..)

theorem ker_le_of_mul (h : q * p = q) : p.ker ≤ q.ker := by
  intro x hx
  rw [mem_ker, ← h, mul_apply, mem_ker.mp hx, map_zero]

theorem lower (hp : p.IsProj U) (hq : q.IsProj V) (h : V ≤ U) :
    ∃ s : X ⟶ₒ X, s.IsProj V ∧ p.ker ≤ s.ker :=
  ⟨_, hq.mul_of_le hp h, ker_le_of_mul (by rw [mul_assoc, hp.sq])⟩

theorem upper (hp : p.IsProj U) (hq : q.IsProj V) (h : U ≤ V) :
    ∃ s : X ⟶ₒ X, s.IsProj V ∧ s.ker ≤ p.ker := by
  refine ⟨q + p - p * q, ?_, ker_le_of_mul ?_⟩
  · rw [← sup_eq_left.mpr h]
    exact hq.sup hp (show q.map U ≤ U by rw [hq.map_of_le h])
  · rw [mul_sub, mul_add, hp.sq, ← mul_assoc, hp.sq, add_sub_cancel_left]

/-- Move to a projector on a nearby cut, given projectors onto target and join. -/
theorem near (hp : p.IsProj U) (hq : q.IsProj V) (hr : r.IsProj (U ⊔ V)) :
    ∃ s : X ⟶ₒ X, s.IsProj V ∧ (s - p).rk ≤ d1 U V := by
  obtain ⟨t, ht, htp⟩ := hp.upper hr le_sup_left
  obtain ⟨s, hs, hts⟩ := ht.lower hq le_sup_right
  refine ⟨s, hs, ?_⟩
  rw [← sub_sub_sub_cancel_left p s t]
  refine (rk_sub_le ..).trans ?_
  rw [ht.rk_sub hp, ht.rk_sub hs, gap_of_le htp, gap_of_le hts, add_zero, add_zero,
    gap_sup, sup_comm, gap_sup, d1_eq, add_comm]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom.IsProj
