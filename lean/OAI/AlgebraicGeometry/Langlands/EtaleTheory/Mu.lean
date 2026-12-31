module

public import OAI.AlgebraicGeometry.Langlands.KummerRoots
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Roots of unity

The sheaf is used at orders invertible on X; we extend unconditionally,
retaining roots of locally invertible order.
Stalks at geometric points are literally roots of unity in the probe field
(up to additive tag and universe lift), even where the order isn't invertible.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {X Y : Spc} {n m : ℕ}

namespace Mu

abbrev Family (X : Spc) := ∀ p : etale.Pt X, Additive p.Fˣ

def Regular (s : Family X) : Prop :=
  ∃ (r : Gm.Section X) (d : ℕ), InvertibleOn X d ∧ d • r = 0 ∧
    ∀ p, Gm.geo p r = s p

lemma Regular.zero : Regular (X := X) 0 :=
  ⟨0,1,.one _,smul_zero _,fun p => map_zero (Gm.geo p)⟩

lemma Regular.pull {s : Family X} (h : Regular s) (f : Y ⟶ X) :
    Regular (fun q => s (q.map f)) := by
  obtain ⟨r,d,hd,hr,e⟩ := h
  exact ⟨Gm.res f r,d,hd.pull f, by rw [← map_nsmul,hr,map_zero], fun q => e (q.map f)⟩

lemma Regular.sub {s t : Family X} (h : Regular s) (g : Regular t) :
    Regular (s - t) := by
  obtain ⟨r,d,hd,hr,e⟩ := h
  obtain ⟨u,a,ha,hu,v⟩ := g
  exact ⟨r-u,d*a,hd.mul ha, by
    rw [nsmul_sub,mul_nsmul,hr,mul_comm,mul_nsmul,hu,smul_zero,smul_zero,sub_self],
    fun p => by rw [map_sub,e,v]; rfl⟩

def Local (s : Family X) : Prop :=
  ∀ p : etale.Pt X, p.Near (fun f => Regular (fun q => s (q.map f)))

lemma Regular.local {s : Family X} (h : Regular s) : Local s :=
  fun p => ⟨_,𝟙 _,etale.id _,h,p,rfl⟩

lemma Local.pull {s : Family X} (h : Local s) (f : Y ⟶ X) :
    Local (fun q => s (q.map f)) := by
  rintro ⟨K,y⟩
  obtain ⟨V,g,hg,e,⟨K',v⟩,w⟩ := h ⟨K,y ≫ f⟩
  change Pt.mk K' (v ≫ g) = Pt.mk K (y ≫ f) at w
  obtain ⟨rfl,w'⟩ := Pt.mk.inj w
  refine ⟨pb f g,pb.fst _ _,etale.fst _ hg,?_,⟨_,pb.lift y v (eq_of_heq w').symm⟩,rfl⟩
  change Regular (fun q => s (q.map (pb.fst _ _ ≫ f)))
  rw [pb.condition]
  exact e.pull (pb.snd _ _)

lemma Local.sub {s t : Family X} (h : Local s) (g : Local t) : Local (s - t) := by
  intro p
  obtain ⟨U,f,hf,e,q,rfl⟩ := h p
  obtain ⟨V,i,hi,v,r,rfl⟩ := g.pull f q
  exact ⟨_,i ≫ f,etale.comp hi hf,(e.pull i).sub v,r,rfl⟩

lemma Local.of_local (s : Family X) (h : ∀ p : etale.Pt X,
    p.Near (fun f => Local (fun q => s (q.map f)))) : Local s := by
  intro p
  obtain ⟨U,f,hf,e,q,rfl⟩ := h p
  obtain ⟨V,i,hi,v,r,rfl⟩ := e q
  exact ⟨_,i ≫ f,etale.comp hi hf,v,r,rfl⟩

lemma Local.zero_near {s : Family X} (h : Local s) (p : etale.Pt X) (e : s p = 0) :
    p.Near (fun f => ∀ q, s (Pt.map q f) = 0) := by
  obtain ⟨U,f,hf,⟨r,d,hd,hr,v⟩,q,rfl⟩ := h p
  obtain ⟨V,g,hg,hg',t,rfl⟩ := Gm.torsion_near q (hd q) hr ((v q).trans e)
  exact ⟨_,g ≫ f,etale.comp hg hf,
    fun x => (v (x.map g)).symm.trans (by rw [← Gm.geo_res,hg',map_zero]; rfl),t,rfl⟩

def atProbe (n : ℕ) (K : GeoFld) : Ab :=
  Ab.of (ULift.{1} (Additive (rootsOfUnity n K)))

abbrev Fiber (n : ℕ) (p : etale.Pt X) : Ab :=
  atProbe n p.probe

/-- Forget the torsion condition, retaining the unit. -/
def read (n : ℕ) (p : etale.Pt X) : Fiber n p →+ Additive p.Fˣ where
  toFun x := .ofMul x.down.toMul.val
  map_zero' := rfl
  map_add' _ _ := rfl

lemma read_injective (n : ℕ) (p : etale.Pt X) : Function.Injective (read n p) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have : x.toMul = y.toMul := Subtype.ext h
  have : x = y := this
  cases this
  rfl

lemma torsion (n : ℕ) (p : etale.Pt X) (x : Fiber n p) : n • read n p x = 0 :=
  x.down.toMul.property

def pack (n : ℕ) (p : etale.Pt X) (x : Additive p.Fˣ) (h : n • x = 0) : Fiber n p :=
  .up (.ofMul ⟨x.toMul,h⟩)

def Mem (n : ℕ) (s : ∀ p : etale.Pt X, Fiber n p) : Prop :=
  Local (fun p => read n p (s p))

/-- Sections constructed from units. -/
def sectionOf (r : Gm.Section X) (h : n • r = 0) (p : etale.Pt X) : Fiber n p :=
  pack _ _ (Gm.geo p r) (by rw [← map_nsmul,h,map_zero])

lemma Mem.sectionOf {d : ℕ} (hd : InvertibleOn X d)
    {r : Gm.Section X} (g : d • r = 0) (h : n • r = 0) :
    Mem n (Mu.sectionOf r h) :=
  Regular.local ⟨r,d,hd,g,fun _ => rfl⟩


lemma repr_law [NeZero n] (P : ∀ p : etale.Pt X, Fiber n p → Prop)
    (h : ∀ {V} (f : V ⟶ X), etale.Chart f → ∀ s, Mem n s →
      ∀ q, P (Pt.map q f) (s q)) :
    ∀ p x, P p x := by
  rintro ⟨K,x⟩ u
  obtain ⟨d,hd,hdn,e⟩ := isPrimitiveRoot_of_mem_rootsOfUnity u.down.toMul.property
  have := IsPrimitiveRoot.coe_units_iff.mpr e
  have hd0 : NeZero d := ⟨hd⟩
  obtain ⟨V,f,t,r,hf,hd',rfl,g,v⟩ :=
    Gm.rootChart x 1 this.neZero'.out _ u.down.toMul.val.ne_zero
      (by rw [map_one]; exact this.pow_eq_one)
  have hr : d • r = 0 := by
    change (d • r).toMul = 1
    exact Units.ext (g.trans (map_one _))
  have hr' : n • r = 0 := by
    obtain ⟨k,rfl⟩ := hdn
    rw [mul_nsmul,hr,smul_zero]
  have he : sectionOf r hr' ⟨K,t⟩ = u := by
    apply read_injective n ⟨K,t⟩
    change (Gm.test t r).toMul = u.down.toMul.val
    exact Units.ext v
  rw [← he]
  exact h f hf _ (Mem.sectionOf hd' hr hr') ⟨K,t⟩

lemma zero_near {s : ∀ p : etale.Pt X, Fiber n p} (h : Mem n s)
    (p) (e : s p = 0) :
    p.Near (fun f => ∀ q, s (Pt.map q f) = 0) := by
  obtain ⟨V,f,hf,v,x⟩ := Local.zero_near h p (by simp [e])
  exact ⟨V,f,hf,fun q => read_injective n _ ((v q).trans (map_zero _).symm),x⟩

end Mu

open Mu in
/-- Sheaf of roots of unity (of locally invertible order). -/
@[instance_reducible]
def Mu (X : Spc) (n : ℕ) [NeZero n] : Sh etale X :=
  ⟨Fiber n,
    fun _ s => Mem n (fun p => (s p : Fiber n p)),
    fun _ => Regular.zero.local,
    fun h g => Local.sub h g,
    fun h f => Local.pull h f,
    fun s => Local.of_local (fun p => read n p (s p)),
    fun h => zero_near h,
    fun _ P => repr_law (fun p x => P p x)⟩

namespace Mu

lemma pull (f : Y ⟶ X) (n : ℕ) [NeZero n] :
    (Mu X n).pull f = Mu Y n := rfl

variable [NeZero n] [NeZero m]

lemma killed (p : etale.Pt X) (x : (Mu X n).pt p) : n • x = 0 := by
  apply read_injective n p
  rw [map_nsmul,map_zero,torsion]

lemma finite (p : etale.Pt X) : Finite ((Mu X n).pt p) := by
  change Finite (ULift (Additive (rootsOfUnity n p.F)))
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
def power (X : Spc) (k : ℕ) (h : n ∣ k*m) : (Mu X n).Hom (Mu X m) where
  pt p := {
    toFun x := pack m p (k • read n p x) (by
      obtain ⟨a,e⟩ := h
      rw [← mul_nsmul,e,mul_nsmul,torsion,smul_zero])
    map_zero' := read_injective m p (show k • (0 : Additive p.Fˣ) = 0 from smul_zero _)
    map_add' x y := read_injective m p (smul_add k (read n p x) (read n p y))
  }
  mem {U u s} hs := by
    have : (Mu X n).Mem u (k • s) := (Mu X n).sec u |>.nsmul_mem hs k
    change Local (fun p => k • read n p (s p))
    simp only [← map_nsmul]
    exact this

lemma read_power (k : ℕ) (h : n ∣ k*m) (p : etale.Pt X) (x) :
    read m p ((power X k h).pt p x) = k • read n p x := rfl

abbrev incl (X : Spc) (h : n ∣ m) : (Mu X n).Hom (Mu X m) :=
  power X 1 (by rwa [one_mul])

lemma read_incl (h : n ∣ m) (p : etale.Pt X) (x) :
    read m p ((incl X h).pt p x) = read n p x :=
  (read_power _ _ _ _).trans (one_smul ℕ _)

abbrev down (X : Spc) (h : m ∣ n) : (Mu X n).Hom (Mu X m) :=
  power X (n / m) (by rw [Nat.div_mul_cancel h])

lemma read_down (h : m ∣ n) (p : etale.Pt X) (x) :
    read m p ((down X h).pt p x) = (n / m) • read n p x := rfl

lemma down_comp {i : ℕ} [NeZero i] (h : m ∣ n) (h' : i ∣ m) :
    (down X h').comp (down X h) = down X (h'.trans h) := by
  apply Sh.Hom.ext
  funext p
  apply AddMonoidHom.ext
  intro x
  apply read_injective i p
  rw [Sh.Hom.comp_pt, AddMonoidHom.comp_apply, read_down, read_down, read_down,
    ← mul_nsmul, ← Nat.mul_div_assoc _ h', Nat.div_mul_cancel h]

end Mu
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
