module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideBase

/-!
# Cutoff layers
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Preadditive
open BSD.P4.Wide

namespace BSD.P4.Tide

universe v u
variable {V : Type} [Nontrivial V] {C : Type u} [Category.{v} C] [Preadditive C]
variable (T : Tide V C)

/-- Compatible arrow defined on sections at all cutoffs. -/
@[ext]
structure Form (K : C) where
  atE (t) {a} (ha : (T.X t).High a) : (T.X t).E a ⟶ K
  inc_atE (t) {a b} (ha : (T.X t).High a) (hab : a ≤ b) :
    (T.X t).inc ha hab ≫ atE t (ha.mono hab) = atE t ha
  alpha_atE {q r a} (h : q ≤ r) (ha : (T.X q).High a) (ha' : (T.X r).High a) :
    T.alpha h ha ha' ≫ atE r ha' = atE q ha

attribute [reassoc (attr := simp)] Form.inc_atE Form.alpha_atE

/-- A *read* layer. (For a layer itself, omit the readings beyond `r`.) -/
structure Step {q r : ℝ} (h : q ≤ r) where
  K : C
  read : T.Form K
  splits {a} (ha : (T.X q).High a) (ha' : (T.X r).High a) :
    Splits (T.alpha h ha ha') (read.atE r ha')

/-- An entire compatible system of read layers at once. -/
structure Atlas where
  step {q r} (h : q ≤ r) : T.Step h
  nested {q r q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    ∃ p : (step h).K ⟶ (step h').K, ∀ (t : ℝ) {a} (ha : (T.X t).High a),
      (step h).read.atE t ha ≫ p = (step h').read.atE t ha

variable {q r t : ℝ} {a b : Pole V}
variable {T}
section
variable {U : Tide V C} {K K' : C} {h : q ≤ r}

@[simps]
def Form.post (R : T.Form K) (f : K ⟶ K') : T.Form K' where
  atE t _ ha := R.atE t ha ≫ f
  inc_atE := by simp
  alpha_atE := by simp

namespace Step
variable (S : T.Step h)

theorem ext {f g : S.K ⟶ K} (hf : S.read.post f = S.read.post g) : f = g := by
  obtain ⟨z,hz,_⟩ := (T.X q).exists_high_ge 0
  obtain ⟨a,ha,hle⟩ := (T.X r).exists_high_ge z
  have := (S.splits (hz.mono hle) ha).ses.epi
  exact (cancel_epi _).mp (congrArg (fun R => R.atE r ha) hf)

@[reassoc (attr := simp)]
theorem read_lo (ha : (T.X q).High a) : S.read.atE q ha = 0 := by
  obtain ⟨b,hb,hle⟩ := (T.X r).exists_high_ge a
  rw [← S.read.inc_atE _ ha hle, ← S.read.alpha_atE h (ha.mono hle) hb,
    (S.splits _ _).ses.zero, Limits.comp_zero]

end Step
end
namespace Atlas

variable (A : T.Atlas)

abbrev K (h : q ≤ r) := (A.step h).K
abbrev read (h : q ≤ r) := (A.step h).read

noncomputable def proj {q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    A.K h ⟶ A.K h' := (A.nested h h' hq hr).choose

@[reassoc (attr := simp)]
theorem read_proj {q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r)
    (t : ℝ) (ha : (T.X t).High a) :
    (A.read h).atE t ha ≫ A.proj h h' hq hr = (A.read h').atE t ha :=
  (A.nested h h' hq hr).choose_spec t ha

@[simp]
theorem proj_self (h : q ≤ r) : A.proj h h le_rfl le_rfl = 𝟙 _ :=
  (A.step h).ext (by ext; simp)

@[reassoc (attr := simp)]
theorem proj_proj {q' r' q'' r''} (h : q ≤ r) (h' : q' ≤ r') (h'' : q'' ≤ r'')
    (hq : q ≤ q') (hr : r' ≤ r) (hq' : q' ≤ q'') (hr' : r'' ≤ r') :
    A.proj h h' hq hr ≫ A.proj h' h'' hq' hr' =
      A.proj h h'' (hq.trans hq') (hr'.trans hr) :=
  (A.step h).ext (by ext; simp)


lemma proj_joint {q t r : ℝ} (h : q ≤ t) (k : t ≤ r)
    {Z : C} {f : Z ⟶ A.K (h.trans k)}
    (h₁ : f ≫ A.proj (h.trans k) h le_rfl k = 0)
    (h₂ : f ≫ A.proj (h.trans k) k h le_rfl = 0) : f = 0 := by
  obtain ⟨a,hq,_⟩ := (T.X q).exists_high_ge 0
  obtain ⟨b,ht,hab⟩ := (T.X t).exists_high_ge a
  obtain ⟨c,hr,hbc⟩ := (T.X r).exists_high_ge b
  have hq := hq.mono (hab.trans hbc)
  have ht := ht.mono hbc
  let p := h.trans k
  let s := ((A.step p).splits hq hr).some
  obtain ⟨y,hy⟩ := ((A.step k).splits ht hr).ses.kernel (f ≫ s.s) (by
    change _ ≫ (A.read k).atE r hr = 0
    rw [Category.assoc, ← A.read_proj p k h le_rfl, s.s_p_assoc, h₂])
  have hf : y ≫ (A.read p).atE t ht = f := by
    rw [← (A.read p).alpha_atE k ht hr, ← Category.assoc, hy, Category.assoc, s.s_p, Category.comp_id]
  obtain ⟨x,hx⟩ := ((A.step h).splits hq ht).ses.kernel y (by
    change _ ≫ (A.read h).atE t ht = 0
    rw [← A.read_proj p h le_rfl k, ← Category.assoc, hf, h₁])
  rw [← hf, ← hx, Category.assoc, Form.alpha_atE, Step.read_lo, Limits.comp_zero]

end Atlas

noncomputable section
variable {U W : Tide V C} {L M N : C} {h : q ≤ r}

namespace Form

theorem exists_pre (R : U.Form L) (f : T ⟶ U) :
    ∃ P : T.Form L, ∀ (t : ℝ) {a b} (ha : (T.X t).High a) (hb : (U.X t).High b)
      (h : (f.app t).Allows a b), (f.app t).onE ha hb h ≫ R.atE t hb = P.atE t ha := by
  have hex (t : ℝ) (a) (ha : (T.X t).High a) :
      ∃ v, ∀ {b} (hb : (U.X t).High b) (h : (f.app t).Allows a b),
        (f.app t).onE ha hb h ≫ R.atE t hb = v := by
    obtain ⟨c,hc,hf,_⟩ := (f.app t).both_high (f.app t) a
    refine ⟨(f.app t).onE ha hc hf ≫ R.atE t hc, ?_⟩
    intro b hb h
    obtain ⟨d,bd,cd⟩ := exists_ge_ge b c
    rw [← R.inc_atE t hb bd, ← R.inc_atE t hc cd, Wide.Hom.onE_inc_assoc, Wide.Hom.onE_inc_assoc]
  choose v hv using hex
  refine ⟨⟨fun t _ ha => v t _ ha, ?_, ?_⟩, fun t _ _ ha hb h => hv t _ ha hb h⟩
  · intro t a b ha hab
    obtain ⟨c,hc,hf,_⟩ := (f.app t).both_high (f.app t) b
    rw [← hv t _ (ha.mono hab) hc hf, Wide.Hom.inc_onE_assoc, hv]
  · intro q' r' a h ha ha'
    obtain ⟨b,hb,hf,_⟩ := (f.app q').both_high (f.app q') a
    obtain ⟨c,hc,hg,_⟩ := (f.app r').both_high (f.app r') a
    obtain ⟨d,bd,cd⟩ := exists_ge_ge b c
    rw [← hv r' _ ha' (hc.mono cd) (hg.mono le_rfl cd),
      f.alpha_onE_assoc h ha ha' (hb.mono bd) _ (hf.mono le_rfl bd), R.alpha_atE, hv]

def pre (R : U.Form L) (f : T ⟶ U) : T.Form L := (exists_pre R f).choose

@[reassoc]
theorem onE_atE (R : U.Form L) (f : T ⟶ U) (t)
    (ha : (T.X t).High a) (hb : (U.X t).High b) (hf : (f.app t).Allows a b) :
    (f.app t).onE ha hb hf ≫ R.atE t hb = (R.pre f).atE t ha :=
  (exists_pre R f).choose_spec t ha hb hf

@[simp]
theorem pre_id (R : T.Form L) : R.pre (𝟙 T) = R := by
  ext t a ha
  rw [← R.onE_atE (𝟙 T) t ha ha (Wide.Hom.Allows.id _ le_rfl)]
  simp

@[simp]
theorem pre_pre (R : W.Form L) (f : T ⟶ U) (g : U ⟶ W) :
    (R.pre g).pre f = R.pre (f ≫ g) := by
  ext t a ha
  obtain ⟨b,hb,hf,_⟩ := (f.app t).both_high (f.app t) a
  obtain ⟨c,hc,hg,_⟩ := (g.app t).both_high (g.app t) b
  rw [← (R.pre g).onE_atE f t ha hb hf, ← R.onE_atE g t hb hc hg,
    Wide.Hom.onE_onE_assoc, ← R.onE_atE (f ≫ g) t ha hc (hf.comp hg)]
  rfl

@[simp] theorem post_id (R : T.Form L) : R.post (𝟙 L) = R := by ext; simp

@[simp]
theorem post_post (R : T.Form L) (f : L ⟶ M) (g : M ⟶ N) :
    (R.post f).post g = R.post (f ≫ g) := by ext; simp

theorem pre_post (R : U.Form L) (f : T ⟶ U) (g : L ⟶ M) :
    (R.pre f).post g = (R.post g).pre f := by
  ext t a ha
  obtain ⟨b,hb,hf,_⟩ := (f.app t).both_high (f.app t) a
  rw [post_atE, ← (R.post g).onE_atE f t ha hb hf, post_atE, R.onE_atE_assoc]

end Form

namespace Step

/-- Respect for the layer readings. -/
def Respects (S : T.Step h) (D : U.Step h) (f : T ⟶ U) : Prop :=
  ∃ m, S.read.post m = D.read.pre f

namespace Respects

variable {S : T.Step h} {D : U.Step h} {E : W.Step h} {f : T ⟶ U} {g : U ⟶ W}

def map (hf : S.Respects D f) : S.K ⟶ D.K := hf.choose

theorem read_map (hf : S.Respects D f) : S.read.post hf.map = D.read.pre f := hf.choose_spec

@[reassoc]
theorem atE_map (hf : S.Respects D f) (t) (ha : (T.X t).High a)
    (hb : (U.X t).High b) (hfab : (f.app t).Allows a b) :
    S.read.atE t ha ≫ hf.map = (f.app t).onE ha hb hfab ≫ D.read.atE t hb := by
  rw [D.read.onE_atE, ← hf.read_map]; rfl

theorem id (S : T.Step h) : S.Respects S (𝟙 _) := ⟨𝟙 _, by simp⟩

theorem comp (hf : S.Respects D f) (hg : D.Respects E g) : S.Respects E (f ≫ g) :=
  ⟨hf.map ≫ hg.map, by rw [← S.read.post_post, hf.read_map, Form.pre_post, hg.read_map, Form.pre_pre]⟩

@[simp] theorem map_id (hf : S.Respects S (𝟙 _)) : hf.map = 𝟙 _ :=
  S.ext (by simp [hf.read_map])

@[reassoc (attr := simp)]
theorem map_map (hf : S.Respects D f) (hg : D.Respects E g) :
    hf.map ≫ hg.map = (hf.comp hg).map :=
  S.ext (by rw [← S.read.post_post, hf.read_map, Form.pre_post, hg.read_map, Form.pre_pre,
    (hf.comp hg).read_map])

theorem congr_map {f' : T ⟶ U} (hf : S.Respects D f) (h : f = f') :
    hf.map = (show S.Respects D f' from h ▸ hf).map := by subst f'; rfl

end Respects
end Step

namespace Atlas

variable {A : T.Atlas} {B : U.Atlas} {C' : W.Atlas} {f : T ⟶ U} {g : U ⟶ W}

def Respects (A : T.Atlas) (B : U.Atlas) (f : T ⟶ U) : Prop :=
  ∀ {q r} (h : q ≤ r), (A.step h).Respects (B.step h) f

theorem Respects.id (A : T.Atlas) : A.Respects A (𝟙 _) := fun _ => .id _

theorem Respects.comp (hf : A.Respects B f) (hg : B.Respects C' g) :
    A.Respects C' (f ≫ g) := fun h => (hf h).comp (hg h)

variable (A)
theorem post_proj {q' r'} (h : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    (A.read h).post (A.proj h h' hq hr) = A.read h' := by ext; simp

variable {A}
@[reassoc]
theorem Respects.map_proj (hf : A.Respects B f) {q' r'} (h : q ≤ r) (h' : q' ≤ r')
    (hq : q ≤ q') (hr : r' ≤ r) :
    (hf h).map ≫ B.proj h h' hq hr = A.proj h h' hq hr ≫ (hf h').map :=
  (A.step h).ext (by rw [← Form.post_post, (hf h).read_map, Form.pre_post, post_proj,
    ← Form.post_post, post_proj, (hf h').read_map])

end Atlas
end
end BSD.P4.Tide

end OAI.NumberTheory.BirchSwinnertonDyer
