module
public import OAI.NumberTheory.BSD.Cat.Gen.Nat
public import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# Extension of natural transformations from variable generators

The model generates by subquotients or covers by quotients.
The domain functor is right exact; codomain functor is left exact
(or unrestricted in the covering case). We can uniquely extend
a transformation given on the model and respecting cut images.

In the full covering case, the condition on cut images is automatic.

This file and other `GenProof` files are implementation details
for proving `GenAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.GenProof
open Stage Stage.Obj
open scoped AddSeed

variable {S : AddSeed} {C D : Stage} {M : S.Model C}
variable {X Y : S.Obj} {A B : C.Obj} {F G : AddFun C D}

/-- A presentation by one generator. Total (quotient alone) if `m`. -/
structure Span (m : Prop) (M : S.Model C) (X : S.Obj) (A : C.Obj) where
  R : C.Obj
  i : R ⟶ₒ M.obj X
  q : R ⟶ₒ A
  inj : Function.Injective i
  surj : Function.Surjective q
  total : m → Function.Surjective i

def rootSpan (m : Prop) (M : S.Model C) (X : S.Obj) : Span m M X (M.obj X) :=
  ⟨_, (M.obj X).id, (M.obj X).id, Function.injective_id, Function.surjective_id,
    fun _ => Function.surjective_id⟩

theorem exists_span (h : M.Covers ∨ M.Generates) (A : C.Obj) :
    ∃ X, Nonempty (Span M.Covers M X A) := by
  by_cases c : M.Covers
  · obtain ⟨X, q, hq⟩ := c A
    exact ⟨X, ⟨⟨_, (M.obj X).id, q, Function.injective_id, hq, fun _ => Function.surjective_id⟩⟩⟩
  · obtain ⟨X, U, V, _, ⟨e⟩⟩ := h.resolve_left c A
    exact ⟨X, ⟨⟨_, V.incl, e.hom ∘ₒ U.cls V, V.incl_injective,
      e.surjective.comp (U.cls_surjective V), fun h => (c h).elim⟩⟩⟩

theorem Span.map_inj (L : Span M.Covers M X A)
    (h : M.Covers ∨ (M.Generates ∧ G.LExact)) :
    Function.Injective (G.map L.i) := by
  rcases h with c|⟨_, hl⟩
  · exact (G.map_bijective ⟨L.inj, L.total c⟩).1
  · exact G.map_injective L.inj

theorem natTrans_ext (M : S.Model C) [F.RExact]
    (h : M.Covers ∨ (M.Generates ∧ G.LExact))
    (a b : F.NatTrans G) (hab : ∀ X, a.app (M.obj X) = b.app (M.obj X)) :
    a = b := by
  apply AddFun.NatTrans.ext
  funext A
  obtain ⟨X, ⟨L⟩⟩ := exists_span (h.imp_right And.left) A
  have hR : a.app L.R = b.app L.R :=
    (Hom.cancel_left (L.map_inj h)).mp (by rw [← a.naturality, ← b.naturality, hab])
  exact (Hom.cancel_right (F.map_surjective L.surj)).mp
    (by rw [a.naturality, b.naturality, hR])

/-- Pull back an epi. -/
theorem span_epi {A B Z : C.Obj} (f : A ⟶ₒ Z) (g : B ⟶ₒ Z)
    (hg : Function.Surjective g) :
    ∃ (P : C.Obj) (p : P ⟶ₒ A) (q : P ⟶ₒ B),
      f ∘ₒ p = g ∘ₒ q ∧ Function.Surjective p ∧ Function.Injective (p.prod q) := by
  let k := f ∘ₒ fst A B - g ∘ₒ snd A B
  let U := k.ker
  refine ⟨_, fst A B ∘ₒ U.incl, snd A B ∘ₒ U.incl, ?_, ?_, U.incl_injective⟩
  · ext x
    exact sub_eq_zero.mp (Hom.mem_ker.mp (U.incl_mem x))
  · intro a
    obtain ⟨b, hb⟩ := hg (f a)
    have hab : (a, b) ∈ U := Hom.mem_ker.mpr (show f a - g b = 0 by rw [hb, sub_self])
    obtain ⟨x, hx⟩ := Hom.mem_range.mp (U.range_incl.ge hab)
    exact ⟨x, congrArg Prod.fst hx⟩

section

variable (M F G)
variable (t : ∀ X, F.obj (M.obj X) ⟶ₒ G.obj (M.obj X))

def Natural : Prop :=
  ∀ {X Y : S.Obj} (f : X ⟶ₚ Y),
    t Y ∘ₒ F.map (M.map f) = G.map (M.map f) ∘ₒ t X

def Respect : Prop :=
  ∀ X (U : (M.obj X).Cut), (t X).map (F.cut U) ≤ G.cut U

variable {M F G t}

theorem Respect.factor (ht : Respect M F G t) (i : A ⟶ₒ M.obj X)
    (hi : Function.Injective i) :
    (t X ∘ₒ F.map i).range ≤ (G.map i).range := by
  have h := ht X (i.map ⊤)
  rwa [F.cut_map_of_injective hi, G.cut_map_of_injective hi, F.cut_top, G.cut_top,
    ← Hom.comp_map, Hom.map_top, Hom.map_top] at h

/-- Pull `t` back to the span and descend through the epi. -/
private def Presents (t : ∀ X, F.obj (M.obj X) ⟶ₒ G.obj (M.obj X))
    (L : Span M.Covers M X A) (a : F.obj A ⟶ₒ G.obj A) : Prop :=
  ∀ (x : F.obj L.R) (y : G.obj L.R),
    t X (F.map L.i x) = G.map L.i y →
    a (F.map L.q x) = G.map L.q y

private theorem presents_exists [F.RExact] (ht : Respect M F G t)
    (h : M.Covers ∨ (M.Generates ∧ G.LExact)) (L : Span M.Covers M X A) :
    ∃ a, Presents t L a := by
  have hr := ht.factor L.i L.inj
  have hinj := L.map_inj h
  -- Lift t along the inclusion.
  obtain ⟨b, hb⟩ : ∃ b, G.map L.i ∘ₒ b = t X ∘ₒ F.map L.i := by
    have lex : (G.map L.i).LExact (G.map L.i).range.proj :=
      ⟨hinj, (G.map L.i).rexact_range.exact⟩
    exact ⟨_, lex.comp_lift _ (Hom.range_le_ker.mp (hr.trans lex.exact.range.le))⟩
  have rex := F.map_rexact (show L.q.ker.incl.RExact L.q from ⟨L.q.lexact_ker.exact, L.surj⟩)
  -- Kernel compatibility for descent.
  have hz : (G.map L.q ∘ₒ b) ∘ₒ F.map L.q.ker.incl = 0 := by
    have hk := ht.factor (L.i ∘ₒ L.q.ker.incl) (L.inj.comp L.q.ker.incl_injective)
    rw [G.map_comp, F.map_comp, ← Hom.assoc, ← hb] at hk
    ext x
    obtain ⟨y, hy⟩ := Hom.mem_range.mp (hk (Hom.range_mem _ x))
    have hy' : b (F.map L.q.ker.incl x) = G.map L.q.ker.incl y := hinj hy.symm
    rw [Hom.comp_apply, Hom.comp_apply, hy', ← Hom.comp_apply, ← G.map_comp,
      L.q.lexact_ker.exact.comp_zero, G.map_zero]
    rfl
  refine ⟨rex.desc _ hz, ?_⟩
  intro x y he
  have he' : b x = y := hinj ((DFunLike.congr_fun hb x).trans he)
  rw [← Hom.comp_apply, rex.desc_comp, Hom.comp_apply, he']

private theorem compare [F.RExact] (hn : Natural M F G t) (ht : Respect M F G t)
    {L : Span M.Covers M X A} {R : Span M.Covers M Y B}
    {a : F.obj A ⟶ₒ G.obj A} {b : F.obj B ⟶ₒ G.obj B}
    (ha : Presents t L a) (hb : Presents t R b) (f : A ⟶ₒ B) :
    b ∘ₒ F.map f = G.map f ∘ₒ a := by
  obtain ⟨P, p, q, e, hp, hm⟩ := span_epi (f ∘ₒ L.q) R.q R.surj
  let k := (L.i ∘ₒ p).prod (R.i ∘ₒ q)
  have hk : Function.Injective k :=
    fun _ _ h => hm (Prod.ext (L.inj (congrArg Prod.fst h)) (R.inj (congrArg Prod.snd h)))
  let j := (M.prodIso X Y).symm.hom ∘ₒ k
  have hj : ∀ x, M.prodIso X Y (j x) = k x := fun x => (M.prodIso X Y).apply_symm_apply (k x)
  have eL : M.map (S.fst X Y) ∘ₒ j = L.i ∘ₒ p := Hom.ext (fun x => congrArg Prod.fst (hj x))
  have eR : M.map (S.snd X Y) ∘ₒ j = R.i ∘ₒ q := Hom.ext (fun x => congrArg Prod.snd (hj x))
  ext z
  obtain ⟨w, rfl⟩ := F.map_surjective L.surj z
  obtain ⟨x, rfl⟩ := F.map_surjective hp w
  obtain ⟨y, hy⟩ := Hom.mem_range.mp
    (ht.factor j ((M.prodIso X Y).symm.injective.comp hk) (Hom.range_mem _ x))
  have natural {Z} (g : S.prod X Y ⟶ₚ Z) :
      t Z (F.map (M.map g ∘ₒ j) x) = G.map (M.map g ∘ₒ j) y := by
    rw [F.map_comp, G.map_comp, Hom.comp_apply, Hom.comp_apply, hy]
    exact DFunLike.congr_fun (hn g) _
  have hL := natural (S.fst X Y)
  rw [eL, G.map_comp, F.map_comp] at hL
  have hR := natural (S.snd X Y)
  rw [eR, G.map_comp, F.map_comp] at hR
  have hF := congrArg F.map e
  have hG := congrArg G.map e
  rw [F.map_comp, F.map_comp, F.map_comp] at hF
  rw [G.map_comp, G.map_comp, G.map_comp] at hG
  calc
    _ = b (F.map R.q (F.map q x)) := congrArg b (DFunLike.congr_fun hF x)
    _ = G.map R.q (G.map q y) := hb _ _ hR
    _ = G.map f (G.map L.q (G.map p y)) := (DFunLike.congr_fun hG y).symm
    _ = _ := congrArg (G.map f) (ha _ _ hL).symm

theorem extend [F.RExact] (h : M.Covers ∨ (M.Generates ∧ G.LExact))
    (hn : Natural M F G t) (ht : Respect M F G t) :
    ∃ a : F.NatTrans G, ∀ X, a.app (M.obj X) = t X := by
  choose X hX using exists_span (h.imp_right And.left)
  choose a ha using fun A => presents_exists ht h (hX A).some
  refine ⟨⟨a, fun f => compare hn ht (ha _) (ha _) f⟩, fun Z => ?_⟩
  have p : Presents t (rootSpan M.Covers M Z) (t Z) := fun _ _ e => e
  simpa only [F.map_id, G.map_id, Hom.comp_id, Hom.id_comp] using
    compare hn ht p (ha (M.obj Z)) (M.obj Z).id

theorem respect_of_full [F.RExact] (hf : M.Full) (hc : M.Covers)
    (hn : Natural M F G t) :
    Respect M F G t := by
  intro X U
  obtain ⟨Y, p, hp⟩ := hc U.sub
  obtain ⟨f, he⟩ := hf (U.incl ∘ₒ p)
  have eq := hn f
  rw [he, F.map_comp, G.map_comp, Hom.assoc] at eq
  have er : (F.map U.incl ∘ₒ F.map p).range = F.cut U := by
    rw [Hom.range_comp, Hom.range_eq_top.mpr (F.map_surjective hp), Hom.map_top]
    rfl
  rw [← er, ← Hom.range_comp, eq]
  rw [AddFun.cut, Hom.range_comp, ← Hom.map_top (G.map U.incl)]
  exact Hom.map_mono _ le_top

end

theorem extend_natTrans (M : S.Model C) (F G : AddFun C D) [F.RExact]
    (h : M.Covers ∨ (M.Generates ∧ G.LExact))
    (t : (M.post F).NatTrans (M.post G))
    (hc : (M.Full ∧ M.Covers) ∨
      (∀ X (U : (M.obj X).Cut), (t.app X).map (F.cut U) ≤ G.cut U)) :
    ∃ a : F.NatTrans G, ∀ X, a.app (M.obj X) = t.app X :=
  extend h t.naturality (hc.elim (fun hh => respect_of_full hh.1 hh.2 t.naturality) id)

section

variable (M F G)
variable (e : ∀ X, F.obj (M.obj X) ≅ₒ G.obj (M.obj X))

structure Good : Prop where
  natural : Natural M F G fun X => (e X).hom
  respect : Respect M F G fun X => (e X).hom
  respect_symm : Respect M G F fun X => (e X).symm.hom

variable {M F G e}

theorem natural_symm (hn : Natural M F G fun X => (e X).hom) :
    Natural M G F fun X => (e X).symm.hom :=
  (AddSeed.Model.NatIso.symm (show (M.post F).NatIso (M.post G) from ⟨e, hn⟩)).naturality

theorem good_of_eq (hn : Natural M F G fun X => (e X).hom)
    (hc : ∀ X (U : (M.obj X).Cut), (e X).hom.map (F.cut U) = G.cut U) :
    Good M F G e :=
  ⟨hn, fun X U => (hc X U).le, fun X U => by rw [← hc, Iso.symm_hom_map]⟩

theorem good_of_full [F.RExact] [G.RExact] (hf : M.Full) (hc : M.Covers)
    (hn : Natural M F G fun X => (e X).hom) :
    Good M F G e :=
  ⟨hn, respect_of_full hf hc hn, respect_of_full hf hc (natural_symm hn)⟩

theorem Good.lift [F.RExact] [G.RExact]
    (h : M.Covers ∨ (M.Generates ∧ F.Exact ∧ G.Exact))
    (he : Good M F G e) :
    ∃ a : F.NatIso G, ∀ X, a.app (M.obj X) = e X := by
  have hF := h.imp_right (fun hh => And.intro hh.1 hh.2.1.toLExact)
  have hG := h.imp_right (fun hh => And.intro hh.1 hh.2.2.toLExact)
  obtain ⟨a, ha⟩ := extend hG he.natural he.respect
  obtain ⟨b, hb⟩ := extend hF (natural_symm he.natural) he.respect_symm
  have ba : b.comp a = .id F := natTrans_ext M hF _ _ (fun X => by simp [ha, hb])
  have ab : a.comp b = .id G := natTrans_ext M hG _ _ (fun X => by simp [ha, hb])
  have bij (A : C.Obj) : Function.Bijective (a.app A) :=
    have l : Function.LeftInverse (b.app A) (a.app A) :=
      DFunLike.congr_fun (congrArg (AddFun.NatTrans.app · A) ba)
    have r : Function.LeftInverse (a.app A) (b.app A) :=
      DFunLike.congr_fun (congrArg (AddFun.NatTrans.app · A) ab)
    ⟨l.injective, fun x => ⟨_, r x⟩⟩
  exact ⟨⟨fun A => ⟨_, bij A⟩, a.naturality⟩, fun X => Iso.ext_hom (ha X)⟩

end

theorem extend_natIso (M : S.Model C) (F G : AddFun C D) [F.RExact] [G.RExact]
    (h : M.Covers ∨ (M.Generates ∧ F.Exact ∧ G.Exact))
    (t : (M.post F).NatIso (M.post G))
    (hc : (M.Full ∧ M.Covers) ∨
      (∀ X (U : (M.obj X).Cut), (t.app X).hom.map (F.cut U) = G.cut U)) :
    ∃ a : F.NatIso G, ∀ X, a.app (M.obj X) = t.app X :=
  Good.lift h (hc.elim (fun hh => good_of_full hh.1 hh.2 t.naturality)
    (fun hh => good_of_eq t.naturality hh))

end OAI.NumberTheory.ShaFiniteness.GenProof
