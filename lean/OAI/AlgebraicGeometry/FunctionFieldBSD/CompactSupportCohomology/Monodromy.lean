module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Lisse
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.FRepExact
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Paths

/-!
# Representation through finite monodromy

Every lisse abelian sheaf is obtained, up to isomorphism, from a representation
of a finite group via a quotient of the path groupoid. We arrange that this
realization, once the quotient is fixed, works uniformly for all representations
and is literally the identity on stalks and maps.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

structure Monodromy (S : Site) (G : Type) [Group G] where
  connected : S.Preconnected
  base : S.pt
  go {x y} : S.FPath x y → G
  refl (x) : go (.refl x) = 1
  trans {x y z} (p : S.FPath x y) (q : S.FPath y z) :
    go (p.trans q) = go q * go p
  localBase : IsLocallyConstant (go (x := base) (y := base))
  surj : Function.Surjective (go (x := base) (y := base))

namespace Monodromy

open Site.FPath

variable {S : Site} {G : Type} [Group G] (m : Monodromy S G)


lemma map₂_of_tr {A B C : S.pt → Type} {a : Sheets A} {b : Sheets B} {c : Sheets C}
    (conn : S.Preconnected)
    (ha : a.Lisse) (hb : b.Lisse) (hc : c.Lisse) {f : ∀ p, A p → B p → C p}
    (h : ∀ p q (g : S.FPath p q) x y, g.tr hc (f p x y) = f q (g.tr ha x) (g.tr hb y)) :
    a.Map₂ b c f := by
  refine (map_of_tr conn (ha.prod hb) hc (f := fun p z => f p z.1 z.2) ?_).curry
  rintro _ _ g ⟨x,y⟩
  rw [tr_prod g ha hb]
  exact h _ _ _ _ _

variable (X : Type) [Finite X] [MulAction G X]

lemma exists_realize :
    ∃ a : Sheets (fun _ : S.pt => X), ∃ ha : a.Lisse,
      ∀ {x y} (p : S.FPath x y) z, p.tr ha z = m.go p • z := by
  let r := MulAction.toPermHom G X
  obtain ⟨a,h,e⟩ := realize_tr (B := fun _ => X) m.connected m.base (fun p => r (m.go p))
    (fun _ => by rw [m.refl,map_one]; rfl)
    (fun _ _ _ _ _ => by rw [m.trans,map_mul]; rfl)
    (m.localBase.comp r)
  exact ⟨a,h,fun p z => by rw [e]; rfl⟩

def sheets := (m.exists_realize X).choose

lemma lisse_sheets : (m.sheets X).Lisse := (m.exists_realize X).choose_spec.choose


lemma tr_sheets {x y} (p : S.FPath x y) (z : X) :
    p.tr (m.lisse_sheets X) z = m.go p • z :=
  (m.exists_realize X).choose_spec.choose_spec p z

section

local instance act (A : FRep G) : MulAction G A where
  smul g x := A.act g x
  one_smul := A.one
  mul_smul := A.mul

abbrev obj (A : FRep G) : AbSh S where
  stalk _ := .of A
  sheets := m.sheets A
  additive := by
    change (m.sheets A).Additive
    have h := m.lisse_sheets A
    constructor
    · refine global_of_tr m.connected h fun x y p => ?_
      rw [m.tr_sheets]
      exact map_zero (A.act _)
    · apply map₂_of_tr m.connected h h h
      intro x y p i j
      rw [m.tr_sheets,m.tr_sheets,m.tr_sheets]
      exact map_add (A.act _) _ _
    · apply map_of_tr m.connected h h
      intro x y p i
      rw [m.tr_sheets,m.tr_sheets]
      exact map_neg (A.act _) _

lemma lisse (A : FRep G) : (m.obj A).Lisse := m.lisse_sheets _

lemma tr_obj (A : FRep G) {x y} (p : S.FPath x y) (z : A) :
    p.tr (m.lisse A) z = A.act (m.go p) z :=
  m.tr_sheets A p z

end


variable {A B C : FRep G}

def map : A.Hom B →+ (m.obj A).Hom (m.obj B) where
  toFun f :=
    { app := fun _ => f.hom
      map := map_of_tr m.connected (m.lisse _) (m.lisse _) (by
        intro x y p i
        rw [m.tr_obj,m.tr_obj]
        exact (f.comm _ _).symm) }
  map_zero' := rfl
  map_add' _ _ := rfl

lemma map_id : m.map (.id A) = .id _ := rfl

lemma map_comp (f : B.Hom C) (g : A.Hom B) :
    m.map (f.comp g) = (m.map f).comp (m.map g) := rfl

lemma shortExact {f : A.Hom B} {g : B.Hom C} (h : FRep.SES f g) :
    AbSh.ShortExact (m.map f) (m.map g) :=
  ⟨fun _ => h.inj, fun _ => h.exact, fun _ => h.surj⟩

/-- Evaluation pairing for a permutation representation. -/
lemma eval_perm (n : ℕ) [NeZero n] :
    (m.obj (FRep.perm G X n)).sheets.Map₂ (m.sheets X) (Sheets.const S (ZMod n))
      (fun _ f x => f x) := by
  apply map₂_of_tr m.connected (m.lisse _) (m.lisse_sheets _) (Sheets.lisse_const S _)
  intro x y p f z
  rw [tr_const, m.tr_obj, m.tr_sheets]
  exact (congrArg f (inv_smul_smul _ _)).symm


/-- Every lisse sheaf is obtained from finite monodromy. -/
theorem present (conn : S.Preconnected) (b : S.pt) (F : AbSh.{_,0} S) (h : F.Lisse) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (m : Monodromy S G) (A : FRep G) (f : (m.obj A).Hom F),
      ∀ x, Function.Bijective (f.app x) := by
  -- Close paths as in Site.FPath.realize.
  let t x := (nonempty conn b x).some
  let i x := (t b).symm.trans (t x)
  let c {x y} (p : S.FPath x y) := (i x).trans (p.trans (i y).symm)
  have cb (p : S.FPath b b) : c p = p := by simp [c,i]; exact trans_refl p
  have ct {x y z} (p : S.FPath x y) (q : S.FPath y z) :
      c (p.trans q) = c q * c p := by
    simp only [mul_def, c, trans_assoc]
    rw [← trans_assoc (i y).symm, symm_trans, refl_trans]
  let r := action h b
  have := h.finite b
  let m : Monodromy S r.range := {
    connected := conn
    base := b
    go p := r.rangeRestrict (c p)
    refl x := by
      have e : c (.refl x) = 1 := by simp [c]; rfl
      rw [e,map_one]
    trans p q := by rw [ct,map_mul]
    surj := by simp only [cb]; exact r.rangeRestrict_surjective
    localBase := by
      simp only [cb]
      rw [IsLocallyConstant.iff_exists_open]
      intro p
      exact ⟨r ⁻¹' {r p}, locallyConstant_action h b _, rfl, fun _ e => Subtype.ext e⟩
  }

  let A : FRep r.range := {
    V := F.stalk b
    act g := {
      toFun := g.val
      map_zero' := by
        obtain ⟨p,rfl⟩ := r.rangeRestrict_surjective g
        exact map_zero (p.trAdd h)
      map_add' := by
        obtain ⟨p,rfl⟩ := r.rangeRestrict_surjective g
        exact map_add (p.trAdd h)
    }
    one _ := rfl
    mul _ _ _ := rfl
  }
  let f : (m.obj A).Hom F := {
    app x := ((i x).trAdd h).toAddMonoidHom
    map := map_of_tr conn (m.lisse A) h (by
      intro x y p z
      rw [m.tr_obj]
      change p.tr h ((i x).tr h z) = (i y).tr h ((c p).tr h z)
      simp [c])
  }
  exact ⟨_, _, inferInstance, m, A, f, fun x => ((i x).tr h).bijective⟩


lemma map_bijective : Function.Bijective (m.map (A := A) (B := B)) := by
  constructor
  · intro f g e
    exact FRep.Hom.ext (congrArg (fun t => t.app m.base) e)
  · intro f
    have h (g : G) (x : A) : f.app m.base (A.act g x) = B.act g (f.app m.base x) := by
      obtain ⟨p,rfl⟩ := m.surj g
      have k := p.tr_map (m.lisse A) (m.lisse B) f.map x
      rw [m.tr_obj, m.tr_obj] at k
      exact k.symm
    let t : A.Hom B := .mk (f.app m.base) h
    use t
    have e := map_unique m.connected (m.lisse A) (m.lisse B)
      (m.map t).map f.map (p := m.base) rfl
    exact AbSh.Hom.ext (funext fun x => DFunLike.coe_injective (congr_fun e x))

def ofTriv (n : ℕ) [NeZero n] :
    (m.obj (FRep.triv G n)).Hom (AbSh.const S (ZMod n)) where
  app _ := .id _
  map := map_of_tr m.connected (m.lisse _) (Sheets.lisse_const S (ZMod n)) (by
    intro x y p i
    rw [tr_const, m.tr_obj]; rfl)

end Monodromy

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
