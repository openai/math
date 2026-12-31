module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Basis

/-! # Negative Tate twist of a sheaf

`NegTwist hn F` is `Hom(Mu,F)` for n invertible.
On n-torsion F this is minus first Tate twist. We don't require this condition
in the definition.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site NumberTheory.Langlands.AG.Space

variable {X Y U : Spc} {n m : ℕ} [NeZero n] [NeZero m]

namespace Mu.Basis

variable (b : Basis X n) (p : etale.Pt X)

lemma exists_multiple (x : Fiber n p) : ∃ i : ℕ, i • b.pt p = x :=
  ⟨_, (b.scale_val p (b.coord p x)).symm.trans (b.scale_coord p x)⟩

lemma hom_ext {A : Type*} [AddCommGroup A] {f g : Fiber n p →+ A}
    (h : f (b.pt p) = g (b.pt p)) : f = g := by
  ext x
  obtain ⟨i,rfl⟩ := b.exists_multiple p x
  rw [map_nsmul,h,map_nsmul]

lemma existsHom {A : Type*} [AddCommGroup A] (a : A) (h : n • a = 0) :
    ∃ f : Fiber n p →+ A, f (b.pt p) = a := by
  let g := ZMod.lift n
    ⟨zmultiplesHom _ a, by rw [zmultiplesHom_apply,natCast_zsmul,h]⟩
  refine ⟨g.comp (b.coord p), ?_⟩
  rw [AddMonoidHom.comp_apply,coord_pt,← Int.cast_one,ZMod.lift_coe]
  exact (zmultiplesHom_apply _ _ _).trans (one_smul ..)

lemma near_multiple {s : ∀ p : etale.Pt X, Fiber n p} (hs : (Mu X n).Global s) :
    p.Near (fun {V} f => ∃ i : ℕ, ∀ q : etale.Pt V, i • b.pt (q.map f) = s (q.map f)) := by
  obtain ⟨i,e⟩ := b.exists_multiple p (s p)
  obtain ⟨V,f,hf,e',hp⟩ := (Mu X n).zero_local
    ((Mu X n).sub_mem (((Mu X n).sec (𝟙 _)).nsmul_mem b.mem i) hs) p (sub_eq_zero.mpr e)
  exact ⟨V,f,hf,⟨i,fun q => sub_eq_zero.mp (e' q)⟩,hp⟩

end Mu.Basis

namespace NegTwist

def homGroup (A B : Ab) := Ab.of (A →+ B)

abbrev Values (n : ℕ) (F : Sh etale X) :=
  ∀ p : etale.Pt X, Mu.Fiber n p →+ F.pt p

def cut {F : Sh etale X} (s : Values n F) (f : Y ⟶ X) : Values n (F.pull f) :=
  fun q => s (q.map f)

def Good (F : Sh etale X) (s : Values n F) : Prop :=
  ∀ {U} (f : U ⟶ X) (t : ∀ p : etale.Pt U, Mu.Fiber n p),
    (Mu U n).Global t → F.Mem f (fun q => s (q.map f) (t q))

variable {F : Sh etale X} {s : Values n F}

lemma Good.cut (h : Good F s) (f : Y ⟶ X) :
    Good (F.pull f) (NegTwist.cut s f) :=
  fun g t ht => h (g ≫ f) t ht

lemma good_local (h : ∀ p : etale.Pt X, p.Near
    (fun f => Good (F.pull f) (cut s f))) : Good F s := by
  intro U f t ht
  apply F.mem_local
  rintro ⟨K,x⟩
  obtain ⟨V,g,hg,e,⟨L,y⟩,w⟩ := h ⟨K,x ≫ f⟩
  obtain ⟨rfl,w'⟩ := Pt.mk.inj w
  refine ⟨pb f g, pb.fst _ _, etale.fst _ hg, ?_,
    ⟨_,pb.lift x y (eq_of_heq w').symm⟩,rfl⟩
  have l : Good (F.pull (pb.snd f g ≫ g)) (cut s (pb.snd f g ≫ g)) :=
    e.cut (pb.snd f g)
  rw [← pb.condition] at l
  exact l (𝟙 _) _ ((Mu U n).mem_pull ht (pb.fst _ _))

lemma good_basis (b : Mu.Basis X n) :
    Good F s ↔ F.Global (fun p => s p (b.pt p)) := by
  refine ⟨fun h => h (𝟙 X) _ b.mem, ?_⟩
  intro h U f t ht
  apply F.mem_local
  intro p
  obtain ⟨V,g,hg,⟨i,e⟩,hp⟩ := (b.pull f).near_multiple p ht
  refine ⟨_,g,hg,?_,hp⟩
  have e' : (fun q : etale.Pt V => s ((q.map g).map f) (t (q.map g))) =
      fun q : etale.Pt V => i • s ((q.map g).map f) (b.pt ((q.map g).map f)) :=
    funext fun q => (congrArg _ (e q).symm).trans (map_nsmul ..)
  exact Eq.mp (congrArg (F.Mem (g ≫ f)) e'.symm)
    (F.mem_pull ((F.sec (𝟙 _)).nsmul_mem h i) (g ≫ f))

lemma Good.zero_near (h : Good F s) (hn : InvertibleOn X n)
    (p) (e : s p = 0) : p.Near (fun f => ∀ q, s (Pt.map q f) = 0) := by
  obtain ⟨V,f,hf,⟨b⟩,q,rfl⟩ := Mu.near_basis p (hn p)
  obtain ⟨U,g,hg,u,r,rfl⟩ := F.zero_local (h f _ b.mem) q (by rw [e]; rfl)
  exact ⟨_, g ≫ f, etale.comp hg hf, fun t =>
    b.hom_ext (t.map g) (u t), r,rfl⟩

lemma repr_basis (b : Mu.Basis X n) (P : ∀ p, (Mu.Fiber n p →+ F.pt p) → Prop)
    (H : ∀ {U} (f : U ⟶ X), etale.Chart f → ∀ s, Good (F.pull f) s →
      ∀ q, P (Pt.map q f) (s q)) :
    ∀ p x, P p x := by
  suffices ∀ p (a : F.pt p) x, x (b.pt p) = a → P p x by
    exact fun p x => this _ _ _ rfl
  apply F.induction_pt
  intro U f hf u hu q x e
  obtain ⟨V,g,hg,v,r,rfl⟩ := F.zero_local ((F.sec f).nsmul_mem hu n) q
    (show n • u q = 0 by rw [← e,← map_nsmul,Mu.killed,map_zero])
  let c := b.pull (g ≫ f)
  choose s hs using fun t => c.existsHom t (u (t.map g)) (v t)
  have hs' : Good (F.pull (g ≫ f)) s := (good_basis c).mpr
    (Eq.mpr (congrArg (F.Mem (g ≫ f)) (funext hs)) (F.mem_pull hu g))
  have : x = s r := c.hom_ext r (e.trans (hs r).symm)
  rw [this]
  exact H _ (etale.comp hg hf) _ hs' _

lemma repr_law (hn : InvertibleOn X n) (P : ∀ p, (Mu.Fiber n p →+ F.pt p) → Prop)
    (H : ∀ {U} (f : U ⟶ X), etale.Chart f → ∀ s, Good (F.pull f) s →
      ∀ q, P (Pt.map q f) (s q)) :
    ∀ p x, P p x := by
  intro p
  obtain ⟨V,f,hf,⟨b⟩,q,rfl⟩ := Mu.near_basis p (hn p)
  exact repr_basis (F := F.pull f) b (fun r s => P (r.map f) s)
    (fun _ hg s hs => H _ (etale.comp hg hf) s hs) q

end NegTwist

open NegTwist in
@[instance_reducible]
def NegTwist (hn : InvertibleOn X n) (F : Sh etale X) : Sh etale X :=
  ⟨fun p => homGroup (Mu.Fiber n p) (F.pt p),
    fun f s => Good (n := n) (F.pull f) s,
    fun u _ f _ _ => F.zero_mem (f ≫ u),
    fun {_ u _ _} h g _ f _ ht => (F.pull u).sub_mem (h f _ ht) (g f _ ht),
    fun h g => Good.cut h g,
    fun {_ u} s => good_local (F := F.pull u) (n := n) (s := s),
    fun {_ u _} h => Good.zero_near h (hn.pull u),
    fun u P => repr_law (F := F.pull u) (hn.pull u) P⟩

namespace NegTwist

variable (hn : InvertibleOn X n) (hm : InvertibleOn X m) (F : Sh etale X)

lemma pull (f : Y ⟶ X) :
    (NegTwist hn F).pull f = NegTwist (hn.pull f) (F.pull f) := rfl

def pair : (NegTwist hn F).Pair (Mu X n) F where
  pt _ := AddMonoidHom.id _
  mem h t := h (𝟙 _) _ t

def eval (b : Mu.Basis X n) : (NegTwist hn F).Hom F where
  pt p := AddMonoidHom.eval (b.pt p)
  mem {_ f} _ h := (good_basis (b.pull f)).mp h

lemma eval_apply (b : Mu.Basis X n) (p) (x : Mu.Fiber n p →+ F.pt p) :
    (eval hn F b).pt p x = x (b.pt p) := rfl

lemma eval_injective (b : Mu.Basis X n) : (eval hn F b).Injective :=
  fun p _ _ e => b.hom_ext p e

lemma eval_bijective (b : Mu.Basis X n) (h : ∀ p (x : F.pt p), n • x = 0) :
    (eval hn F b).Bijective :=
  fun p => ⟨eval_injective hn F b p, fun y => b.existsHom p y (h p y)⟩

variable {F} {G H : Sh etale X}

def map (f : F.Hom G) : (NegTwist hn F).Hom (NegTwist hn G) where
  pt p := AddMonoidHom.mk' (fun x => (f.pt p).comp x)
    (fun _ _ => AddMonoidHom.ext (fun _ => map_add (f.pt p) _ _))
  mem h _ e _ ht := f.mem (h e _ ht)

lemma eval_map (b : Mu.Basis X n) (f : F.Hom G) :
    (eval hn G b).comp (map hn f) = f.comp (eval hn F b) := rfl

variable (F)

/-- The transition triangle. Precomposing with reduction of roots
gives an injection; when the sheaf is killed by m it is an iso. Thus the
Tate transition over a map F→G is `map` then inverse `pre`. -/
def pre (h : m ∣ n) : (NegTwist hm F).Hom (NegTwist hn F) where
  pt p := AddMonoidHom.mk'
    (fun x => AddMonoidHom.comp x ((Mu.down X h).pt p)) (fun _ _ => rfl)
  mem k _ f _ ht := k f _ ((Mu.down _ h).mem ht)

lemma eval_pre (b : Mu.Basis X n) (h : m ∣ n) :
    (eval hn F b).comp (pre hn hm F h) = eval hm F (b.down h) := rfl

lemma pre_injective (h : m ∣ n) : (pre hn hm F h).Injective := by
  intro p
  obtain ⟨U,f,hf,⟨b⟩,q,rfl⟩ := Mu.near_basis p (hn p)
  intro x y e
  exact eval_injective (hm.pull f) (F.pull f) (b.down h) q
    (congrArg ((eval (hn.pull f) (F.pull f) b).pt q) e)

lemma pre_bijective (h : m ∣ n) (k : ∀ p (y : F.pt p), m • y = 0) :
    (pre hn hm F h).Bijective := by
  intro p
  refine ⟨pre_injective hn hm F h p, ?_⟩
  obtain ⟨U,f,hf,⟨b⟩,q,rfl⟩ := Mu.near_basis p (hn p)
  intro y
  let yb := (eval (hn.pull f) (F.pull f) b).pt q y
  obtain ⟨x,e⟩ := (eval_bijective (hm.pull f) (F.pull f) (b.down h)
    (fun _ => k _) q).2 yb
  exact ⟨x,eval_injective (hn.pull f) (F.pull f) b q e⟩

end NegTwist

lemma Mu.down_surjective (hn : InvertibleOn X n) (h : m ∣ n) :
    (Mu.down X h).Surjective := by
  intro p
  obtain ⟨U,f,hf,⟨b⟩,q,rfl⟩ := Mu.near_basis p (hn p)
  intro y
  obtain ⟨i,e⟩ := (b.down h).exists_multiple q y
  refine ⟨i • b.pt q, ?_⟩
  exact (map_nsmul ((Mu.down U h).pt q) _ _).trans e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
