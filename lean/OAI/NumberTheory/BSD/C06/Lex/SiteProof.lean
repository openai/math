module
public import OAI.NumberTheory.BSD.C06.Lex.Site
import OAI.NumberTheory.BSD.AG.VB.Bicart
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.Cat.ExactCriteria
import OAI.NumberTheory.BSD.AG.Pos.Koszul

noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage AG

public theorem lexCogenFill : LexCogenAPI where
  cokernel h := h.coker

namespace SiteProof

variable {X : Space} {I : Type} {M : I → VB X} {C : Stage}
variable {Q Q' Q'' : C.Obj} {A B D W : VB X}
variable {S : LexChart}

/-! ## The right extension as cones on generalized elements -/

/-- Would-be elements at A (parameterized by Q). -/
structure Cone (T : SecData M C) (A : VB X) (Q : C.Obj) where
  leg (i : I) (f : A ⟶ᵥ M i) : Q ⟶ₒ T.obj i
  add (i : I) (f g : A ⟶ᵥ M i) : leg i (f + g) = leg i f + leg i g
  naturality (i j : I) (a : M i ⟶ᵥ M j) (f : A ⟶ᵥ M i) :
    leg j (a.comp f) = (T.map i j a).comp (leg i f)

variable {T : SecData M C}

namespace Cone

theorem ext {x y : Cone T A Q} (h : ∀ i f, x.leg i f = y.leg i f) : x = y := by
  cases x; cases y; cases funext₂ h; rfl

theorem zero (x : Cone T A Q) (i : I) : x.leg i 0 = 0 := by
  simpa using x.add i 0 0

def legAdd (x : Cone T A Q) (i : I) : (A ⟶ᵥ M i) →+ (Q ⟶ₒ T.obj i) :=
  ⟨⟨_, x.zero i⟩, x.add i⟩

theorem sub (x : Cone T A Q) (i : I) (f g : A ⟶ᵥ M i) :
    x.leg i (f - g) = x.leg i f - x.leg i g :=
  (x.legAdd i).map_sub _ _

theorem sum {ι : Type} [Fintype ι] (x : Cone T A Q) (i : I) (f : ι → (A ⟶ᵥ M i)) :
    x.leg i (∑ k, f k) = ∑ k, x.leg i (f k) :=
  map_sum (x.legAdd i) _ _

instance : Zero (Cone T A Q) :=
  ⟨⟨fun _ _ => 0, fun _ _ _ => (add_zero _).symm,
    fun _ _ _ _ => (Obj.Hom.comp_zero _).symm⟩⟩

def pull (x : Cone T A Q) (t : Q' ⟶ₒ Q) : Cone T A Q' where
  leg i f := (x.leg i f).comp t
  add _ _ _ := by rw [x.add, Obj.Hom.add_comp]
  naturality _ _ _ _ := by rw [x.naturality, Obj.Hom.assoc]

def map (f : A ⟶ᵥ B) (x : Cone T A Q) : Cone T B Q where
  leg i g := x.leg i (g.comp f)
  add _ _ _ := by rw [VB.Hom.add_comp, x.add]
  naturality _ _ _ _ := by rw [VB.Hom.assoc, x.naturality]

theorem pull_comp (x : Cone T A Q) (t : Q' ⟶ₒ Q) (t' : Q'' ⟶ₒ Q') :
    x.pull (t.comp t') = (x.pull t).pull t' := rfl

theorem map_comp (g : B ⟶ᵥ D) (f : A ⟶ᵥ B) (x : Cone T A Q) :
    x.map (g.comp f) = (x.map f).map g :=
  ext fun i a => congrArg (x.leg i) (VB.Hom.assoc a g f).symm

theorem map_id (x : Cone T A Q) : x.map A.id = x :=
  ext fun i a => congrArg (x.leg i) (VB.Hom.comp_id a)

theorem zero_map (x : Cone T A Q) : x.map (0 : A ⟶ᵥ B) = 0 :=
  ext fun i a => (congrArg (x.leg i) (VB.Hom.comp_zero a)).trans (x.zero i)

theorem zero_pull (x : Cone T A Q) : x.pull (0 : Q' ⟶ₒ Q) = 0 :=
  ext fun _ _ => Obj.Hom.comp_zero _

theorem pull_map (x : Cone T A Q) (f : A ⟶ᵥ B) (t : Q' ⟶ₒ Q) :
    (x.map f).pull t = (x.pull t).map f := rfl

end Cone

structure ConeLex (T : SecData M C) (f : A ⟶ᵥ B) (g : B ⟶ᵥ D) : Prop where
  complex : g.comp f = 0
  inj {Q : C.Obj} : Function.Injective (Cone.map f (T := T) (Q := Q))
  lift {Q : C.Obj} (y : Cone T B Q) : y.map g = 0 → ∃ x, Cone.map f x = y

def IsLex (T : SecData M C) : Prop :=
  ∀ ⦃A B D : VB X⦄ ⦃f : A ⟶ᵥ B⦄ ⦃g : B ⟶ᵥ D⦄, VB.SES f g → ConeLex T f g

theorem IsLex.comp (h : IsLex T) {f : A ⟶ᵥ B} {g : B ⟶ᵥ W} (hs : VB.SES f g)
    {i : W ⟶ᵥ D} (hi : i.Inj) :
    ConeLex T f (i.comp g) := by
  refine ⟨?_, fun {_} => (h hs).inj, ?_⟩
  · rw [VB.Hom.assoc, hs.comp_zero, VB.Hom.comp_zero]
  intro Q y hy
  obtain ⟨_, _, hi'⟩ := hi.coker
  apply (h hs).lift
  apply (h hi').inj
  rwa [Cone.map_comp] at hy

/-! ## Representability -/

/-- A representative in C for cones. -/
structure Rep (T : SecData M C) (A : VB X) where
  obj : C.Obj
  pt : Cone T A obj
  universal {Q : C.Obj} : Function.Bijective (pt.pull (Q' := Q))

namespace Rep

variable (a : Rep T A) (b : Rep T B) (d : Rep T D)

def map (f : A ⟶ᵥ B) : a.obj ⟶ₒ b.obj :=
  (b.universal.surjective (a.pt.map f)).choose

theorem pull_map (f : A ⟶ᵥ B) :
    b.pt.pull (a.map b f) = a.pt.map f :=
  (b.universal.surjective (a.pt.map f)).choose_spec

theorem pull_map_comp (f : A ⟶ᵥ B) (q : Q ⟶ₒ a.obj) :
    b.pt.pull ((a.map b f).comp q) = (a.pt.pull q).map f := by
  rw [Cone.pull_comp, pull_map, Cone.pull_map]

theorem leg_map (f : A ⟶ᵥ B) (i : I) (g : B ⟶ᵥ M i) :
    (b.pt.leg i g).comp (a.map b f) = a.pt.leg i (g.comp f) :=
  congrArg (fun z => z.leg i g) (a.pull_map b f)

theorem map_id : a.map a A.id = a.obj.id :=
  a.universal.injective ((a.pull_map _ _).trans a.pt.map_id)

theorem map_comp (g : B ⟶ᵥ D) (f : A ⟶ᵥ B) :
    a.map d (g.comp f) = (b.map d g).comp (a.map b f) := by
  apply d.universal.injective
  rw [pull_map, pull_map_comp, pull_map, Cone.map_comp]

theorem map_add (f g : A ⟶ᵥ B) :
    a.map b (f + g) = a.map b f + a.map b g := by
  apply b.universal.injective
  apply Cone.ext
  intro i k
  change (b.pt.leg i k).comp _ = (b.pt.leg i k).comp _
  rw [leg_map, Obj.Hom.comp_add, leg_map, leg_map, VB.Hom.comp_add, Cone.add]

theorem bijective (a' : Rep T A) : Function.Bijective (a.map a' A.id) := by
  have key (r s : Rep T A) : (s.map r A.id).comp (r.map s A.id) = r.obj.id := by
    rw [← map_comp, VB.Hom.comp_id, map_id]
  exact Function.bijective_iff_has_inverse.mpr ⟨a'.map a A.id,
    fun x => DFunLike.congr_fun (key a a') x, fun x => DFunLike.congr_fun (key a' a) x⟩

/-- Representability of kernels. -/
theorem kernel {f : A ⟶ᵥ B} {g : B ⟶ᵥ D} (h : ConeLex T f g) :
    ∃ a : Rep T A, (a.map b f).LExact (b.map d g) := by
  let p := b.map d g
  let K := p.ker.sub
  let j := p.ker.incl
  have hj : j.LExact (b.map d g) := p.lexact_ker
  obtain ⟨x, hx⟩ := h.lift (b.pt.pull j) (by
    rw [← pull_map_comp b d, hj.exact.comp_zero, Cone.zero_pull])
  have fac {Q} (q : Q ⟶ₒ K) : b.pt.pull (j.comp q) = (x.pull q).map f := by
    rw [Cone.pull_comp, ← hx, Cone.pull_map]
  have univ {Q} : Function.Bijective (x.pull (Q' := Q)) := by
    constructor
    · intro q q' he
      apply (Obj.Hom.cancel_left hj.injective).mp
      apply b.universal.injective
      rw [fac, fac, he]
    · intro z
      obtain ⟨t, ht⟩ := b.universal.surjective (z.map f)
      have h0 : (b.map d g).comp t = 0 := by
        apply d.universal.injective
        rw [pull_map_comp, ht, ← Cone.map_comp, h.complex, Cone.zero_map, Cone.zero_pull]
      refine ⟨hj.lift t h0, h.inj ?_⟩
      rw [← fac, Obj.Hom.LExact.comp_lift, ht]
  let a : Rep T A := ⟨K, x, univ⟩
  have eq : a.map b f = j := b.universal.injective ((a.pull_map b f).trans hx)
  exact ⟨a, by rw [eq]; exact hj⟩

theorem map_lex {f : A ⟶ᵥ B} {g : B ⟶ᵥ D} (h : ConeLex T f g) :
    (a.map b f).LExact (b.map d g) := by
  obtain ⟨a', ha'⟩ := b.kernel d h
  have ha := ha'.precomp (a.bijective a')
  rwa [← map_comp, VB.Hom.comp_id] at ha

/-- A sum of probes. -/
theorem probes (T : SecData M C) (i : I) (n : ℕ) :
    Nonempty (Rep T (VB.pi (fun _ : Fin n => M i))) := by
  let L := fun _ : Fin n => M i
  let Z := fun _ : Fin n => T.obj i
  let x : Cone T (VB.pi L) (C.pi Z) :=
    { leg j f := ∑ k, (T.map i j (f.comp (VB.single L k))).comp (Obj.eval Z k)
      add _ _ _ := by simp only [VB.Hom.add_comp, SecData.map_add,
        Obj.Hom.add_comp, Finset.sum_add_distrib]
      naturality j j' a f := by
        rw [Obj.Hom.comp_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [VB.Hom.assoc, SecData.map_comp T i j j', Obj.Hom.assoc] }
  have xp (k : Fin n) : x.leg i (VB.proj L k) = Obj.eval Z k := by
    dsimp only [x]
    rw [Finset.sum_eq_single k]
    · rw [VB.proj_single, T.map_id, Obj.Hom.id_comp]
    · intro l _ hl
      rw [VB.proj_single_of_ne _ hl.symm, T.map_zero, Obj.Hom.zero_comp]
    · exact fun h => False.elim (h (Finset.mem_univ k))
  refine ⟨⟨_, x, ?_⟩⟩
  intro Q
  constructor
  · intro q q' h
    apply Obj.Hom.ext; intro r; funext k
    have e : (x.leg i (VB.proj L k)).comp q = (x.leg i (VB.proj L k)).comp q' :=
      congrArg (fun z => z.leg i (VB.proj L k)) h
    rw [xp] at e
    exact DFunLike.congr_fun e r
  · intro z
    let t : Q ⟶ₒ C.pi Z := .pi fun k => z.leg i (VB.proj L k)
    have fac (k) : (Obj.eval Z k).comp t = z.leg i (VB.proj L k) := rfl
    refine ⟨t, Cone.ext fun j f => ?_⟩
    change (x.leg j f).comp t = _
    dsimp only [x]
    rw [Obj.Hom.sum_comp]
    simp_rw [Obj.Hom.assoc, fac, ← z.naturality, VB.Hom.assoc]
    rw [← z.sum, ← VB.Hom.comp_sum, VB.sum_single_comp_proj, VB.Hom.comp_id]

/-- Pass to all bundles by a copresentation. -/
theorem representable (hc : VB.Cogen M) (h : IsLex T) (A : VB X) : Nonempty (Rep T A) := by
  obtain ⟨i, m, f, hf⟩ := hc A
  obtain ⟨W, g, hg⟩ := hf.coker
  obtain ⟨j, n, t, ht⟩ := hc W
  obtain ⟨b⟩ := probes T i m
  obtain ⟨d⟩ := probes T j n
  obtain ⟨a, -⟩ := b.kernel d (h.comp hg ht)
  exact ⟨a⟩

/-- Automatic identification over probes. -/
theorem probe_bijective (i : I) (a : Rep T (M i)) :
    Function.Bijective (a.pt.leg i (M i).id) := by
  let z : Cone T (M i) (T.obj i) :=
    { leg j f := T.map i j f
      add j := T.map_add i j
      naturality j j' := T.map_comp i j j' }
  obtain ⟨t, ht⟩ := a.universal.surjective z
  have fac (j : I) (f : M i ⟶ᵥ M j) : (a.pt.leg j f).comp t = T.map i j f :=
    congrArg (fun x => x.leg j f) ht
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨t, ?_, fun _ => DFunLike.congr_fun ((fac i _).trans (T.map_id i)) _⟩
  have e : t.comp (a.pt.leg i (M i).id) = a.obj.id := by
    apply a.universal.injective
    apply Cone.ext; intro j f
    change (a.pt.leg j f).comp (t.comp _) = a.pt.leg j f
    rw [← Obj.Hom.assoc, fac, ← a.pt.naturality, VB.Hom.comp_id]
  exact fun x => DFunLike.congr_fun e x

end Rep

theorem realize_of_isLex (U : I → S.Obj) {T : SecData (fun i => (U i).vb) C}
    (hc : LexMod.Cogen U) (h : IsLex T) :
    ∃ F : LexMod S C, Nonempty ((F.restrict U).Iso T) := by
  let r (A : S.Obj) := (Rep.representable hc h A.vb).some
  let F : LexMod S C :=
    { obj A := (r A).obj
      map A B := (r A).map (r B)
      map_id A := (r A).map_id
      map_comp A B D := (r A).map_comp (r B) (r D)
      map_add A B := (r A).map_add (r B)
      map_ses A B D _ _ hs := (r A).map_lex (r B) (r D) (h hs) }
  refine ⟨F, ⟨⟨fun i => ⟨_, Rep.probe_bijective i (r (U i))⟩, ?_⟩⟩⟩
  intro i j f
  let a := r (U i)
  let b := r (U j)
  change (b.pt.leg j (U j).vb.id).comp (a.map b f) =
    (T.map i j f).comp (a.pt.leg i (U i).vb.id)
  rw [Rep.leg_map, ← a.pt.naturality, VB.Hom.comp_id, VB.Hom.id_comp]

/-! ## Proving ConeLex from pencils

Fix a SES with quotient W. Extend components into "high" probes across
the SES; extend components into all probes by induction. -/

variable {P : Type} {s : Line.Setup X P}

/-- Extension property against bundles with prescribed quotient. -/
def High (W D : VB X) : Prop :=
  ∀ ⦃A B : VB X⦄ ⦃f : A ⟶ᵥ B⦄ ⦃g : B ⟶ᵥ W⦄, VB.SES f g →
    ∀ u : A ⟶ᵥ D, ∃ v, VB.Hom.comp v f = u

def Reach (s : Line.Setup X P) (M : I → VB X) : Prop :=
  ∀ (W : VB X) (q : I → Prop),
    (∀ i, High W (M i) → q i) →
    (∀ i p j, ((M i).twist (s.d p) ≃ᵥ M j) → q j → q i) →
    ∀ i, q i

structure Ready (T : SecData M C) (s : Line.Setup X P) : Prop where
  reach : Reach s M
  lex : T.PencilLex s

namespace Ready

variable (r : Ready T s)
include r

/-- Equality detected by maps into high probes. -/
theorem detect (W : VB X) (i : I) (b c : Q ⟶ₒ T.obj i)
    (h : ∀ j, High W (M j) → ∀ a, (T.map i j a).comp b = (T.map i j a).comp c) :
    b = c := by
  revert i
  apply r.reach W
  · intro i hi b c h
    have e := h i hi (M i).id
    rwa [T.map_id, Obj.Hom.id_comp, Obj.Hom.id_comp] at e
  · intro i p j e ih b c h
    obtain ⟨k, _, e', _, _⟩ := r.lex j p
    apply (Obj.Hom.cancel_left (r.lex.lexact p i j k e e').injective).mp
    have test (a : M i ⟶ᵥ M j) : (T.map i j a).comp b = (T.map i j a).comp c := by
      apply ih
      intro l hl d
      rw [← Obj.Hom.assoc, ← Obj.Hom.assoc, ← T.map_comp]
      apply h l hl
    exact Obj.Hom.ext fun x => Prod.ext (DFunLike.congr_fun (test ((s.pen p).stepS e)) x)
      (DFunLike.congr_fun (test ((s.pen p).stepT e)) x)

variable {f : A ⟶ᵥ B} {g : B ⟶ᵥ W} (h : VB.SES f g)
include h

theorem injective : Function.Injective (Cone.map f (T := T) (Q := Q)) := by
  intro x x' eq
  apply Cone.ext
  intro i u
  apply r.detect W
  intro j hj a
  obtain ⟨v, hv⟩ := hj h (a.comp u)
  rw [← x.naturality, ← x'.naturality, ← hv]
  exact congrArg (fun z => z.leg j v) eq

variable {y : Cone T B Q}

/-- Desired condition on one leg of a lift. -/
def Fits (f : A ⟶ᵥ B) (y : Cone T B Q) (i : I) (u : A ⟶ᵥ M i)
    (b : Q ⟶ₒ T.obj i) : Prop :=
  ∀ j (a : M i ⟶ᵥ M j) (v : B ⟶ᵥ M j), v.comp f = a.comp u →
    (T.map i j a).comp b = y.leg j v

omit r in
theorem fits_of_extends (hy : y.map g = 0) (i : I) (w : B ⟶ᵥ M i) :
    Fits f y i (w.comp f) (y.leg i w) := by
  intro j a v hv
  obtain ⟨d, hd⟩ := h.exists_desc (a.comp w - v) (by
    rw [VB.Hom.sub_comp, hv, VB.Hom.assoc, sub_self])
  have e : y.leg j (d.comp g) = 0 := congrArg (fun z => z.leg j d) hy
  rw [← sub_eq_zero, ← y.naturality, ← y.sub, ← hd, e]

/-- Automatic compatibility of any legs satisfying Fits. -/
theorem compatible {i j : I} {u : A ⟶ᵥ M i} {b : Q ⟶ₒ T.obj i}
    {u' : A ⟶ᵥ M j} {b' : Q ⟶ₒ T.obj j}
    (hb : Fits f y i u b) (hb' : Fits f y j u' b')
    (k : I) (a : M i ⟶ᵥ M k) (a' : M j ⟶ᵥ M k) (he : a.comp u = a'.comp u') :
    (T.map i k a).comp b = (T.map j k a').comp b' := by
  apply r.detect W
  intro l hl d
  rw [← Obj.Hom.assoc, ← Obj.Hom.assoc, ← T.map_comp, ← T.map_comp]
  obtain ⟨v, hv⟩ := hl h ((d.comp a).comp u)
  rw [hb l _ v hv, hb' l _ v (by rw [hv, VB.Hom.assoc, he, VB.Hom.assoc])]

section step

variable (i : I) (p : P) (j : I) (e : (M i).twist (s.d p) ≃ᵥ M j) (u : A ⟶ᵥ M i)

omit h in
/-- Test Fits after taking a pencil step on both sides. -/
theorem fit_of_pair (b : Q ⟶ₒ T.obj i)
    (hs : Fits f y j (((s.pen p).stepS e).comp u) ((T.map i j ((s.pen p).stepS e)).comp b))
    (ht : Fits f y j (((s.pen p).stepT e).comp u) ((T.map i j ((s.pen p).stepT e)).comp b)) :
    Fits f y i u b := by
  intro k a v hv
  obtain ⟨l, _, e', _, hc⟩ := r.lex k p
  apply (Obj.Hom.cancel_left hc.injective).mp
  let a' := a.advance e e'
  have test {d : M i ⟶ᵥ M j} (d' : M k ⟶ᵥ M l)
      (hd : Fits f y j (d.comp u) ((T.map i j d).comp b))
      (sq : a'.comp d = d'.comp a) :
      (T.map k l d').comp ((T.map i k a).comp b) = (T.map k l d').comp (y.leg k v) := by
    rw [← Obj.Hom.assoc, ← T.map_comp, ← sq, T.map_comp i j l, Obj.Hom.assoc,
      ← y.naturality]
    apply hd
    rw [VB.Hom.assoc, hv, ← VB.Hom.assoc, ← sq, VB.Hom.assoc]
  exact Obj.Hom.ext fun x => Prod.ext
    (DFunLike.congr_fun (test _ hs (a.advance_stepS e e' (s.pen p))) x)
    (DFunLike.congr_fun (test _ ht (a.advance_stepT e e' (s.pen p))) x)

include e in
/-- Lift through the pencil. -/
theorem of_step (ih : ∀ v, ∃ b, Fits f y j v b) :
    ∃ b, Fits f y i u b := by
  obtain ⟨k, _, e', _, _⟩ := r.lex j p
  let P := s.pen p
  let s₀ := P.stepS e
  let t₀ := P.stepT e
  let s₁ := P.stepS e'
  let t₁ := P.stepT e'
  have square : t₁.comp s₀ = s₁.comp t₀ := by
    have ses : VB.SES (s₀.prod t₀) ((-t₁).coprod s₁) := P.ses_link e e'
    have h0 := ses.comp_zero
    rwa [VB.Hom.coprod_prod, VB.Hom.neg_comp, neg_add_eq_zero] at h0
  obtain ⟨bs, hs⟩ := ih (s₀.comp u)
  obtain ⟨bt, ht⟩ := ih (t₀.comp u)
  have rel := r.compatible h hs ht k t₁ s₁ (by rw [← VB.Hom.assoc, square, VB.Hom.assoc])
  have eq : (T.pencilRow P j k e').comp (bs.prod bt) = 0 := by
    apply Obj.Hom.ext; intro x
    exact neg_add_eq_zero.mpr (DFunLike.congr_fun rel x)
  have hl := r.lex.lexact p i j k e e'
  let b := hl.lift (bs.prod bt) eq
  have pair : (T.pencilCol P i j e).comp b = bs.prod bt := hl.comp_lift _ eq
  have hbs : (T.map i j s₀).comp b = bs :=
    Obj.Hom.ext fun x => congrArg Prod.fst (DFunLike.congr_fun pair x)
  have hbt : (T.map i j t₀).comp b = bt :=
    Obj.Hom.ext fun x => congrArg Prod.snd (DFunLike.congr_fun pair x)
  rw [← hbs] at hs
  rw [← hbt] at ht
  exact ⟨b, r.fit_of_pair i p j e u b hs ht⟩

end step

theorem exists_fit (hy : y.map g = 0) : ∀ i u, ∃ b, Fits f y i u b := by
  apply r.reach W
  · intro i hi u
    obtain ⟨v, rfl⟩ := hi h u
    exact ⟨_, fits_of_extends h hy i v⟩
  · intro i p j e ih u
    exact r.of_step h i p j e u ih

theorem lift (hy : y.map g = 0) : ∃ x, Cone.map f x = y := by
  choose z hz using r.exists_fit h hy
  let x : Cone T A Q :=
    { leg := z
      naturality i j a u := by
        have he := r.compatible h (hz j (a.comp u)) (hz i u) j (M j).id a
          (VB.Hom.id_comp _)
        rwa [T.map_id, Obj.Hom.id_comp] at he
      add i u u' := by
        apply r.detect W
        intro j hj a
        obtain ⟨v, hv⟩ := hj h (a.comp u)
        obtain ⟨v', hv'⟩ := hj h (a.comp u')
        have e : (v + v').comp f = a.comp (u + u') := by
          rw [VB.Hom.add_comp, hv, hv', VB.Hom.comp_add]
        rw [Obj.Hom.comp_add, hz i _ j a _ e, hz i u j a v hv, hz i u' j a v' hv', y.add] }
  refine ⟨x, Cone.ext fun i v => ?_⟩
  have he := hz i (v.comp f) i (M i).id v (VB.Hom.id_comp _).symm
  rw [T.map_id, Obj.Hom.id_comp] at he
  exact he

omit h in
theorem isLex : IsLex T :=
  fun _ _ _ _ _ ses => ⟨ses.comp_zero, fun {_} => r.injective ses, fun _ => r.lift ses⟩

end Ready

theorem high_of_noExt (h : W.NoExt A) (e : A ≃ᵥ D) : High W D := by
  intro B _ f _ ses u
  obtain ⟨_, i, _, _, hc, hc', _⟩ := ses.pushout (e.inv.comp u)
  obtain ⟨r, hr⟩ := h hc'
  refine ⟨(e.hom.comp r).comp i, ?_⟩
  rw [VB.Hom.assoc, hc.w, VB.Hom.assoc, ← VB.Hom.assoc r, hr, VB.Hom.id_comp,
    ← VB.Hom.assoc, e.hom_inv, VB.Hom.id_comp]

theorem reach_of_site {L : I → Line X} (hs : s.IsSite L)
    (e : ∀ i, (L i).vb ≃ᵥ M i) :
    Reach s M :=
  fun W q split step =>
    hs.reach W q
      (fun i h => split i (high_of_noExt h (e i)))
      (fun i p j a => step i p j
        (((e i).symm.twist _).trans
          ((VB.isoLineTwist _ _).trans (a.vb.trans (e j)))))

end SiteProof

/-! ## Acyclicity -/

namespace SiteProof

variable {S : LexChart} {C : Stage} {F : LexMod S C}
variable {A B D E W : VB S.X}

/-- Acyclicity against a fixed quotient. -/
def Clears (F : LexMod S C) (W A : VB S.X) : Prop :=
  ∀ ⦃B : VB S.X⦄ ⦃f : A ⟶ᵥ B⦄ ⦃g : B ⟶ᵥ W⦄, VB.SES f g →
    Function.Surjective (F.hom g)

theorem clears_iff : (∀ W, Clears F W A) ↔ F.Acyclic A :=
  ⟨fun h => LexMod.acyclic_of_surj (fun _ W _ _ ses => h W ses),
    fun h _ _ _ _ ses => (h.short ses).surjective⟩

theorem surj_of_split {i : A ⟶ᵥ B} {p : B ⟶ᵥ W} (ses : VB.SES i p)
    (r : B ⟶ᵥ A) (hr : r.comp i = A.id) :
    Function.Surjective (F.hom p) := by
  obtain ⟨s, hs⟩ := ses.split_iff.mp ⟨r, hr⟩
  intro x
  exact ⟨F.hom s x, by rw [← F.hom_comp_apply, hs, F.hom_id, Obj.id_apply]⟩

theorem High.clears (h : High W A) : Clears F W A := by
  intro _ _ _ ses
  obtain ⟨r, hr⟩ := h ses A.id
  exact surj_of_split ses r hr

theorem extension {i : A ⟶ᵥ B} {p : B ⟶ᵥ D} (h : VB.SES i p)
    (ha : F.Acyclic A) (hd : F.Acyclic D) : F.Acyclic B := by
  apply LexMod.acyclic_of_surj
  intro _ _ _ _ ses
  obtain ⟨_, q, _, r, hs, hs', _, rfl⟩ := h.comp_coker ses
  rw [F.hom_comp]
  exact (hd.short hs').surjective.comp (ha.short hs).surjective

/-- Propagate backwards through a SES remaining short. -/
theorem Clears.step {i : A ⟶ᵥ B} {p : B ⟶ᵥ D} (h : VB.SES i p)
    (hp : Function.Surjective (F.hom p)) (hb : Clears F W B) :
    Clears F W A := by
  intro E f _ ses x
  obtain ⟨_, k, j, g, hc, hj, rfl⟩ := ses.pushout i
  obtain ⟨q, hk, eq⟩ := hc.flip.coker h
  obtain ⟨y, hy⟩ := hb hj x
  obtain ⟨b, hq⟩ := hp (F.hom q y)
  have hz : F.hom q (y - F.hom j b) = 0 := by
    rw [map_sub, ← F.hom_comp_apply, eq, hq, sub_self]
  obtain ⟨e, he⟩ := (F.hom_ses hk).exact.exists_eq hz
  refine ⟨e, ?_⟩
  rw [F.hom_comp_apply, he, map_sub, hy,
    (F.hom_ses hj).exact.apply_eq_zero, sub_zero]

theorem retract (i : A ⟶ᵥ B) (p : B ⟶ᵥ A) (e : p.comp i = A.id)
    (hb : F.Acyclic B) : F.Acyclic A := by
  obtain ⟨_, _, h⟩ := (VB.Hom.inj_of_leftInverse p e).coker
  exact clears_iff.mp fun W => (clears_iff.mpr hb W).step h (surj_of_split h p e)

/-- Surjectivity stable by base change. -/
theorem basechange {i : A ⟶ᵥ B} {p : B ⟶ᵥ D} (h : VB.SES i p)
    {j : A ⟶ᵥ E} {q : E ⟶ᵥ W} (h' : VB.SES j q)
    (k : B ⟶ᵥ E) (r : D ⟶ᵥ W) (hi : k.comp i = j) (hp : q.comp k = r.comp p)
    (hq : Function.Surjective (F.hom q)) :
    Function.Surjective (F.hom p) := by
  obtain ⟨N, f, g, s, hc, hs, he⟩ := h'.pullback r
  obtain ⟨t, hft, hgt⟩ := hc.exists_lift k p hp
  have ht : t.Bij := by
    refine h.bij_middle hs ?_ (by rw [hgt, VB.Hom.id_comp]) A.bij_id D.bij_id
    rw [VB.Hom.comp_id]
    apply hc.ext_to
    · rw [he, ← VB.Hom.assoc, hft, hi]
    · rw [hs.comp_zero, ← VB.Hom.assoc, hgt, h.comp_zero]
  rw [← hgt, F.hom_comp]
  suffices hg : Function.Surjective (F.hom g) from hg.comp (F.homIso ht.iso).surjective
  intro y
  obtain ⟨x, hx⟩ := hq (F.hom r y)
  have hz : (F.hom q).desc (F.hom (-r)) (x, y) = 0 := by
    rw [F.hom_neg]
    exact add_neg_eq_zero.mpr hx
  obtain ⟨z, hz'⟩ := (F.hom_prod_ses hc.ses).exact.exists_eq hz
  exact ⟨z, congrArg Prod.snd hz'⟩

/-- Push the test SES along both projections. Surjectivity over one
of the resulting sequences combines with surjectivity over the other
after base change to the first one's middle term. -/
theorem Clears.prod (ha : Clears F W A) (hb : Clears F W B) :
    Clears F W (A.prod B) := by
  intro E i p h
  obtain ⟨_, k, _, q, hc, hq, ek⟩ := h.pushout (VB.snd A B)
  obtain ⟨_, l, _, r, hd, hr, el⟩ := h.pushout (VB.fst A B)
  rw [← ek, F.hom_comp]
  suffices hk : Function.Surjective (F.hom k) from (hb hq).comp hk
  refine basechange (hc.ses_right (VB.ses_inl_snd ..)) hr l q ?_
    (el.trans ek.symm) (ha hr)
  rw [← VB.Hom.assoc, hd.w, VB.Hom.assoc, VB.fst_inl, VB.Hom.comp_id]

/-- Transfer the row-surjectivity test through tags and products. -/
theorem row_surj (U V : S.Obj) (a b : U.vb ⟶ᵥ V.vb)
    (h : Function.Surjective ((-F.map U V a).desc (F.map U V b))) :
    Function.Surjective (F.hom ((-a).coprod b)) := by
  let R : S.Obj := .ofVB (U.vb.prod U.vb)
  let f := (-a).coprod b
  have hf : F.hom f = (F.toVB V).hom.comp (F.map R V f) := by
    rw [F.toVB_hom, ← F.map_comp, VB.Hom.id_comp]
    rfl
  change Function.Surjective (F.hom f)
  rw [hf]
  suffices hs : Function.Surjective (F.map R V f) from (F.toVB V).surjective.comp hs
  dsimp only [R, f]
  rw [F.map_coprod U U V, F.map_neg]
  exact h.comp (F.prodObjIso U U).surjective

theorem acyclic {I P : Type} (U : I → S.Obj) {s : Line.Setup S.X P}
    (hr : Reach s (fun i => (U i).vb)) (h : (F.restrict U).PencilFull s) (i : I) :
    F.Acyclic (U i).vb := by
  apply clears_iff.mp
  intro W
  revert i
  apply hr W
  · exact fun _ hi => hi.clears
  intro i p j e hj
  obtain ⟨k, _, e', _, _⟩ := h j p
  exact (hj.prod hj).step ((s.pen p).ses_link e e')
    (row_surj (U j) (U k) ((s.pen p).stepT e') ((s.pen p).stepS e')
      (h.short p i j k e e').surjective)

end SiteProof

open SiteProof

public theorem lexSiteFill : LexSiteAPI where
  extension h := extension h
  retract i p := retract i p
  realize U _ hs e h :=
    realize_of_isLex U (LexMod.cogen_of_site U hs e)
      (Ready.isLex ⟨reach_of_site hs e, h⟩)
  acyclic _ _ _ _ _ U hs e := acyclic U (reach_of_site hs e)

end OAI.NumberTheory.BSD
