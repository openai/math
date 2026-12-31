module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Sub
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Image
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice

/-! # Finiteness after push for stratified towers -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function Filter

variable {ℓ : ℕ} {T U : Tower ℓ} {S : Site} {X Y : Spc}
variable {A : Adic ℓ S X}

namespace Adic

/-- Only finitely many stalks up to isomorphism as towers. -/
def Few (A : Adic ℓ S X) : Prop :=
  ∃ F : Finset (S.Pt X), ∀ p, ∃ q ∈ F, ∃ f : (A.pt q).Hom (A.pt p), f.Bijective

variable {a b c : ℕ}

def drop (A : Adic ℓ S X) (e : a ≤ b) : (A.obj b).Hom (A.obj a) where
  pt p := (A.pt p).drop e
  mem := by
    induction b, e using Nat.le_induction with
    | base =>
      simp only [Tower.drop_self]
      intro _ _ _ h
      exact h
    | succ b e ih =>
      intro _ _ _ h
      simp only [Tower.drop_succ _ e]
      exact ih ((A.step b).mem h)

lemma drop_self : A.drop (le_refl a) = (A.obj a).id :=
  Sh.Hom.ext (funext fun _ => Tower.drop_self ..)

lemma drop_succ (e : a ≤ b) : A.drop (Nat.le_succ_of_le e) = (A.drop e).comp (A.step b) :=
  Sh.Hom.ext (funext fun _ => Tower.drop_succ _ e)

lemma drop_drop (e : a ≤ b) (f : b ≤ c) : (A.drop e).comp (A.drop f) = A.drop (le_trans e f) :=
  Sh.Hom.ext (funext fun p => AddMonoidHom.ext (Tower.drop_drop (A.pt p) e f))

lemma drop_pt (e : a ≤ b) (p) : (A.drop e).pt p = (A.pt p).drop e := rfl

lemma image_drop (f : X ⟶ Y) (i) (e : a ≤ b) :
    (A.image f i).drop e = (A.drop e).image f i := by
  induction b,e using Nat.le_induction with
  | base => rw [drop_self,drop_self,Sh.id_image]; rfl
  | succ b e ih => rw [drop_succ e,ih,drop_succ e,Sh.Hom.comp_image]; rfl

end Adic

namespace Tower

lemma eventually_injective_pi (T : Tower ℓ) [Finite T.lim] :
    ∀ᶠ n in atTop, Injective (T.π n) := by
  suffices ∀ᶠ n in atTop, ∀ x y : T.lim, x.val n = y.val n → x = y from this
  simp only [eventually_all]
  intro x y
  by_cases e : x = y
  · exact Eventually.of_forall fun _ _ => e
  obtain ⟨a,h⟩ : ∃ a, x.val a ≠ y.val a := not_forall.mp (mt lim.ext' e)
  filter_upwards [eventually_ge_atTop a] with n g i
  rw [← x.drop g,i,y.drop] at h
  contradiction

end Tower

namespace Adic
namespace Few

variable (few : A.Few)
include few

lemma uniform (P : Tower ℓ → ℕ → Prop)
    (g : ∀ {T U} (f : Tower.Hom T U), f.Bijective → ∀ n, P T n → P U n)
    (h : ∀ p, ∀ᶠ n in atTop, P (A.pt p) n) :
    ∀ᶠ n in atTop, ∀ p, P (A.pt p) n := by
  obtain ⟨F,k⟩ := few
  have : ∀ᶠ n in atTop, ∀ q : F, P (A.pt q) n := eventually_all.mpr fun q => h q
  filter_upwards [this] with n hn p
  obtain ⟨q,hq,f,hf⟩ := k p
  exact g f hf n (hn ⟨q,hq⟩)

variable [Fact ℓ.Prime]

lemma injective_pi (fin : ∀ p, Finite (A.pt p).lim) :
    ∀ᶠ n in atTop, ∀ p, Injective ((A.pt p).π n) := by
  refine few.uniform (fun T n => Injective (T.π n)) ?_ (fun _ => Tower.eventually_injective_pi _)
  intro T U f hf n i x y e
  obtain ⟨x,rfl⟩ := hf.lim.2 x
  obtain ⟨y,rfl⟩ := hf.lim.2 y
  exact congrArg _ (i ((hf n).1 e))

variable (t : ∀ p, (A.pt p).FiniteLevels)
include t

lemma stable (a) :
    ∀ᶠ b in atTop, ∀ p (e : a ≤ b) x, ∃ y : (A.pt p).lim, y.val a = (A.pt p).drop e x := by
  refine few.uniform (fun T b => ∀ (e : a ≤ b) x, ∃ y : T.lim, y.val a = T.drop e x) ?_ ?_
  · intro T U f hf n i e x
    obtain ⟨x,rfl⟩ := (hf n).2 x
    obtain ⟨y,hy⟩ := i e x
    exact ⟨f.lim y, by rw [Tower.Hom.lim_val,hy,f.drop]⟩
  · intro p
    obtain ⟨b,e,k⟩ := (t p).stable a
    filter_upwards [eventually_ge_atTop b] with n g _ x
    rw [← Tower.drop_drop _ e g]
    exact k _

variable (fin : ∀ p, Finite (A.pt p).lim)
include fin

lemma short : ∃ b, ∀ n, ∃ m, ∃ e : n ≤ m, ∃ g : b ≤ m, ∃ f, A.drop e = Sh.Hom.comp f (A.drop g) := by
  obtain ⟨a,i⟩ := (few.injective_pi fin).exists
  obtain ⟨b,s,ab⟩ := ((few.stable t a).and (eventually_ge_atTop a)).exists
  refine ⟨b,fun n => ?_⟩
  let k := max b n
  have bk : b ≤ k := le_max_left ..
  have nk : n ≤ k := le_max_right ..
  have ak := le_trans ab bk
  obtain ⟨m,u,km⟩ := ((few.stable t k).and (eventually_ge_atTop k)).exists
  have am := le_trans ak km
  obtain ⟨f,hf⟩ := (A.drop am).range.injective.lift (A.drop ab) (by
    intro p x
    obtain ⟨y,hy⟩ := s p ab x
    exact ⟨(A.drop am).factor.pt p (y.val m), (y.drop am).trans hy⟩)
  obtain ⟨g,hg⟩ := (A.drop am).factor_surjective.desc (A.drop (le_trans nk km)) (by
    intro p x hx
    have z : (A.pt p).drop am x = 0 := congrArg Subtype.val hx
    obtain ⟨y,hy⟩ := u p km x
    have : y = 0 := i p (by
      rw [map_zero,Tower.π_apply,← y.drop ak,hy,Tower.drop_drop,z])
    rw [drop_pt,← Tower.drop_drop _ nk km,← hy,this,Tower.lim.zero_val,map_zero])
  refine ⟨m,le_trans nk km,le_trans bk km,g.comp f,?_⟩
  have bm := le_trans bk km
  have ef : f.comp (A.drop bm) = (A.drop am).factor := by
    have : (A.drop am).range.ι.comp (f.comp (A.drop bm)) = A.drop am :=
      calc
        _ = ((A.drop am).range.ι.comp f).comp _ := rfl
        _ = _ := by rw [hf,drop_drop]
    ext p x
    apply Subtype.ext
    exact congrArg (fun j => j.pt p x) this
  rw [← hg,← ef]; rfl

lemma finite_image (f : X ⟶ Y) (i q)
    (h : ((A.image f i).pt q).FiniteLevels) : Finite ((A.image f i).pt q).lim := by
  obtain ⟨b,u⟩ := few.short t fin
  have := h b
  apply Finite.of_injective (((A.image f i).pt q).π b)
  intro x y e
  change x.val b = y.val b at e
  refine Tower.lim.ext' fun n => ?_
  obtain ⟨m,a,c,g,hg⟩ := u n
  rw [← x.drop a,← y.drop a, ← drop_pt, image_drop,hg, Sh.Hom.comp_image, ← image_drop,
    Sh.Hom.comp_pt,drop_pt,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,x.drop,y.drop,e]

end Few
end Adic

namespace Tower

variable [Fact ℓ.Prime] {C D : Tower ℓ}

lemma Hom.Injective.fg {f : T.Hom U} (hf : f.Injective) (h : U.FG) : T.FG := by
  have := h.module
  exact Module.Finite.of_injective _ hf.lim

lemma Hom.Surjective.fg {f : T.Hom U} (hf : f.Surjective) (s : T.FiniteLevels)
    (h : T.FG) : U.FG := by
  have := h.module
  exact Module.Finite.of_surjective _ (hf.lim s)

lemma fg_diagram
    {p : T.Hom U} {i : U.Hom T} {c : U.Hom C} {d : T.Hom D}
    (t : T.FiniteLevels) (u : U.FiniteLevels)
    (h : Tower.Exact p c) (k : Tower.Exact i d)
    (fc : Finite C.lim) (fd : Finite D.lim)
    (e : ∀ x, i.lim (p.lim x) = ℓ • x) : T.FG := by
  choose r hr using fun x : c.lim.range => x.prop
  choose s hs using fun x : d.lim.range => x.prop
  rw [fg_iff]
  refine Finite.of_surjective
    (fun a : d.lim.range × c.lim.range => mod ℓ T.lim 1 (s a.1 + i.lim (r a.2))) ?_
  intro x
  obtain ⟨x,rfl⟩ := mod_surjective _ _ _ x
  obtain ⟨y,hy⟩ := (k.lim u (x - s (d.lim.rangeRestrict x))).mp (by rw [map_sub,hs]; exact sub_self _)
  obtain ⟨z,hz⟩ := (h.lim t (y - r (c.lim.rangeRestrict y))).mp (by rw [map_sub,hr]; exact sub_self _)
  refine ⟨(d.lim.rangeRestrict x, c.lim.rangeRestrict y), Eq.symm ?_⟩
  rw [← sub_eq_zero, ← map_sub,mod_zero,pow_one]
  exact ⟨z, by rw [← e,hz,map_sub,hy,sub_sub]⟩

lemma Q_zero_of_finite (T : Tower ℓ) [Finite T.lim] : Subsingleton T.Q := by
  obtain ⟨n,h⟩ := T.eventually_injective_pi.exists
  rw [Q_zero_iff]
  exact fun x => (of_eq_zero x).mpr ⟨n+1,h (by rw [map_zero,map_nsmul,T.killed])⟩

lemma FG.finite_of_killed (h : T.FG) (z : ∀ n (x : T.obj n), ℓ • x = 0) : Finite T.lim :=
  h.finite_of_Q (Q_zero_iff.mpr fun x => (of_eq_zero x).mpr
    ⟨1, lim.ext' fun n => by rw [pow_one,lim.nsmul_val,z]; rfl⟩)

end Tower

namespace Adic

variable {B C : Adic ℓ S X}

lemma Exact.at_pt {f : A.Hom B} {g : B.Hom C} (h : Exact f g) (p) :
    Tower.Exact (f.pt p) (g.pt p) := fun n => h n p

lemma Hom.nsmul_app_pt (f : A.Hom B) (k : ℕ) (n p x) :
    ((k • f).app n).pt p x = k • (f.app n).pt p x :=
  map_nsmul (AddMonoidHom.mk' (fun f : A.Hom B => (f.app n).pt p x) (fun _ _ => rfl)) k f

lemma Hom.nsmul_image (g : A.Hom B) (k : ℕ) (f : X ⟶ Y) (i) :
    (k • g).image f i = k • g.image f i :=
  map_nsmul (AddMonoidHom.mk' (fun g : A.Hom B => g.image f i)
    (fun _ _ => Hom.add_image ..)) k g

variable [Fact ℓ.Prime] {f : X ⟶ Y}

/-- The hypotheses used for the finite generation argument at q. -/
structure PushData (A : Adic ℓ S X) (f : X ⟶ Y) (q : S.Pt Y) : Prop where
  few : A.Few
  fg : ∀ p, (A.pt p).FG
  levels : ∀ p, (A.pt p).FiniteLevels
  images : ∀ i, ((A.image f i).pt q).FiniteLevels

namespace PushData

variable {q : S.Pt Y}

lemma finite_image (a : A.PushData f q) (fin : ∀ p, Finite (A.pt p).lim) (i) :
    Finite ((A.image f i).pt q).lim :=
  a.few.finite_image a.levels fin f i q (a.images i)

lemma zero_image (a : A.PushData f q) (z : ∀ p, Subsingleton (A.pt p).Q) (i) :
    Subsingleton ((A.image f i).pt q).Q := by
  have := a.finite_image (fun p => (a.fg p).finite_of_Q (z p)) i
  exact Tower.Q_zero_of_finite _

lemma fg_image (a : A.PushData f q)
    (m : A.Hom A) (e : m = ℓ • A.id)
    (k : m.ker.obj.PushData f q)
    (r : m.range.obj.PushData f q)
    (c : m.range.quot.PushData f q)
    (i) : ((A.image f i).pt q).FG := by
  refine Tower.fg_diagram (a.images i) (r.images i)
    ((m.ses_factor.image_exact_right f i).at_pt q)
    ((m.range.ses.image_exact_middle f i).at_pt q)
    (k.finite_image ?_ _) (c.finite_image ?_ _) ?_
  · intro p
    refine (k.fg p).finite_of_killed (fun n x => ?_)
    apply m.ker.injective n p
    rw [map_nsmul,map_zero]
    subst m
    exact (Hom.nsmul_app_pt A.id ℓ n p x.val).symm.trans x.prop
  · intro p
    refine (c.fg p).finite_of_killed (fun n x => ?_)
    obtain ⟨x,rfl⟩ := m.range.surjective n p x
    rw [← map_nsmul]
    exact (m.exact_quot n p _).mpr ⟨x, by rw [e,Hom.nsmul_app_pt]; rfl⟩

  · have hm : (m.range.ι.image f i).comp (m.factor.image f i) = ℓ • (A.image f i).id := by
      rw [← Hom.comp_image,m.comp_factor,e,Hom.nsmul_image,id_image]
    intro x
    refine Tower.lim.ext' fun n => ?_
    rw [Tower.lim.nsmul_val]
    exact (congrArg (fun g => (g.app n).pt q (x.val n)) hm).trans (Hom.nsmul_app_pt ..)

end PushData
end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
