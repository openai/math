module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Arrow

/-!
# Additive structure on effective arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff

variable {A X Y Z : Obj} {s : Red A X} {t : Red A Y} {f : Eff X Y}

lemma On.plus (p : f.On s t) {s' : Red A X} {t'} (q : f.On s' t') :
    f.On (s+s') (t+t') := by
  obtain ⟨_,x,y,h,i⟩ := f.rep
  obtain ⟨_,u,v,k,e,d⟩ := (i.local_iff h ..).mp p
  obtain ⟨_,a,b,l,e',d'⟩ := (i.local_iff h ..).mp (q.pre u)
  refine (i.local_iff h ..).mpr ⟨_,a ≫ʳ u,a ≫ʳ v + b,l.comp k,?_,?_⟩
  · simp only [Red.comp_add,Red.assoc,Red.add_comp,e,e']
  · simp only [Red.comp_add,Red.assoc,Red.add_comp,d,d']

lemma common (f : Eff X Y) (g : Eff X Z) :
    ∃ A, ∃ s : Red A X, ∃ t v, s.Cover ∧ f.On s t ∧ g.On s v := by
  obtain ⟨_,s,t,h,p⟩ := f.rep
  obtain ⟨_,u,_,k,q⟩ := g.lift s
  exact ⟨_,_,_,_,k.comp h,p.pre u,q⟩

instance : Zero (Eff X Y) := ⟨of 0⟩

lemma zero_on (s : Red A X) : (0 : Eff X Y).On s 0 :=
  (on_of ..).mpr (Red.comp_zero _).symm

lemma add_rel (f g : Eff X Y) :
    Describes (f.b + g.b) (fun ⦃_⦄ s t => ∃ a b, f.On s a ∧ g.On s b ∧ t = a+b) where
  pre := by
    rintro _ _ _ ⟨_,_,p,q,rfl⟩ _ u; exact ⟨_,_,p.pre u,q.pre u,Red.comp_add ..⟩
  unique := by
    rintro _ _ _ _ ⟨_,_,p,q,rfl⟩ ⟨_,_,r,s,rfl⟩; rw [p.unique r,q.unique s]
  rep := by
    obtain ⟨_,_,_,_,h,p,q⟩ := common f g
    exact ⟨_,_,_,h,_,_,p,q,rfl⟩
  sound := by
    rintro _ _ _ ⟨_,_,p,q,rfl⟩
    constructor
    · rw [Red.b_add,p.sound.beta,q.sound.beta,CM.comp_add]
    · intro z
      rw [Red.edge_add (p.sound.ghost z) (q.sound.ghost z),p.sound.jet z,q.sound.jet z,
          CM.add_pull]

instance : Add (Eff X Y) := ⟨fun f g => (add_rel f g).eff⟩

lemma On.add (p : f.On s t) {g : Eff X Y} {v} (q : g.On s v) :
    (f+g).On s (t+v) :=
  (add_rel f g).pair ⟨_,_,p,q,rfl⟩

instance : Neg (Eff X Y) := ⟨fun f => f ≫ᵉ of (-Red.id Y)⟩

lemma On.neg (p : f.On s t) : (-f).On s (-t) :=
  p.comp ((on_of (-Red.id Y) ..).mpr (by simp))

instance : AddCommGroup (Eff X Y) where
  zero_add f := by
    obtain ⟨_,_,_,h,p⟩ := f.rep
    exact ext h ((zero_on _).add p) (by rwa [zero_add])
  add_zero f := by
    obtain ⟨_,_,_,h,p⟩ := f.rep
    exact ext h (p.add (zero_on _)) (by rwa [add_zero])
  add_assoc f g k := by
    obtain ⟨_,s,_,_,h,p,q⟩ := common f g
    obtain ⟨_,u,_,i,r⟩ := k.lift s
    apply ext (i.comp h) (((p.pre u).add (q.pre u)).add r)
    rw [add_assoc]
    exact (p.pre u).add ((q.pre u).add r)
  add_comm f g := by
    obtain ⟨_,_,_,_,h,p,q⟩ := common f g
    exact ext h (p.add q) (by rw [add_comm]; exact q.add p)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by
    obtain ⟨_,_,_,h,p⟩ := f.rep
    exact ext h (p.neg.add p) (by rw [neg_add_cancel]; exact zero_on _)

variable (f f' : Eff X Y) (g g' : Eff Y Z)

lemma b_add : (f+f').b = f.b + f'.b := (add_rel f f').beta

@[simp] lemma of_add (s t : Red X Y) : of (s+t) = of s + of t :=
  ext (Red.cover_id _) (on_of_id _) ((on_of_id _).add (on_of_id _))

lemma comp_add : f ≫ᵉ (g+g') = f ≫ᵉ g + f ≫ᵉ g' := by
  obtain ⟨_,_,t,_,h,p,q⟩ := chain f g
  obtain ⟨_,u,_,k,r⟩ := g'.lift t
  exact ext (k.comp h) ((p.pre u).comp ((q.pre u).add r))
    (((p.pre u).comp (q.pre u)).add ((p.pre u).comp r))

lemma add_comp : (f+f') ≫ᵉ g = f ≫ᵉ g + f' ≫ᵉ g := by
  obtain ⟨_,s,_,_,h,p,q⟩ := chain f g
  obtain ⟨_,u,v,k,r⟩ := f'.lift s
  obtain ⟨_,a,_,l,t⟩ := g.lift v
  have m := (p.pre u).pre a
  have n := (q.pre u).pre a
  exact ext (l.comp (k.comp h)) ((m.add (r.pre a)).comp (n.plus t))
    ((m.comp n).add ((r.pre a).comp t))

def before : Eff Y Z →+ Eff X Z := AddMonoidHom.mk' (f ≫ᵉ ·) (comp_add f)
def after : Eff X Y →+ Eff X Z := AddMonoidHom.mk' (· ≫ᵉ g) (add_comp · · g)
def realize : Eff X Y →+ H Y ⇒ᶜ H X := AddMonoidHom.mk' b b_add

@[simp] lemma comp_zero : f ≫ᵉ (0 : Eff Y Z) = 0 := map_zero f.before
@[simp] lemma zero_comp : (0 : Eff X Y) ≫ᵉ g = 0 := map_zero g.after

@[simp] lemma of_zero : of (0 : Red X Y) = 0 := rfl
@[simp] lemma b_zero : (0 : Eff X Y).b = 0 := map_zero realize
@[simp] lemma b_sub : (f-f').b = f.b - f'.b := map_sub realize _ _


open Function

lemma zsmul_bij (n : ℤ) (hn : n ≠ 0) : Bijective (fun x : Eff X Y => n • x) := by
  have h : Bijective (n • id X).b := by
    have hu : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
    rw [show (n • id X).b = n • (id X).b from map_zsmul realize n (id X),
      b_id,← Int.cast_smul_eq_zsmul ℚ]
    exact hu.smul_bijective
  obtain ⟨u,a,c⟩ := iso h
  have e (x : Eff X Y) : (n • id X) ≫ᵉ x = n • x := by
    rw [show _ ≫ᵉ x = n • (id X ≫ᵉ x) from map_zsmul x.after n _, id_comp]
  have l : LeftInverse (u ≫ᵉ ·) (fun x : Eff X Y => n • x) := by
    intro x; beta_reduce; rw [← e,← assoc,c,id_comp]
  exact ⟨l.injective, fun x => ⟨u ≫ᵉ x, by beta_reduce; rw [← e,← assoc,a,id_comp]⟩⟩

opaque rat (X Y) : Module ℚ (Eff X Y) :=
  letI : IsLocalizedModule (nonZeroDivisors ℤ) (LinearMap.id : Module.End ℤ (Eff X Y)) :=
    { map_units := fun x => (Module.End.isUnit_iff _).mpr (zsmul_bij x (nonZeroDivisors.ne_zero x.property))
      surj := fun y => ⟨(y,1), one_smul _ _⟩
      exists_of_eq := fun {x y} (h : x = y) => ⟨1,by rw [h]⟩ }
  IsLocalizedModule.module (nonZeroDivisors ℤ) LinearMap.id

attribute [instance] rat

/-- From raw. -/
def raw : (X ⟶ᵈ Y) →+ Eff X Y :=
  (AddMonoidHom.mk' of of_add).comp Red.q

lemma raw_def (s : X ⟶ᵈ Y) : raw s = of (Red.q s) := rfl

@[simp] lemma b_raw (s : X ⟶ᵈ Y) : (raw s).b = Raw.b s := by simp [raw_def]

lemma raw_id (X : Obj) : raw X.id = id X := rfl

lemma raw_post (s : X ⟶ᵈ Y) (t : Y ⟶ᵈ Z) :
    raw (s ≫ᵈ t) = raw s ≫ᵉ raw t := by
  simp [raw_def,of_comp]

lemma raw_cancel {s : A ⟶ᵈ X} (hs : (Raw.b s).Sect)
    (he : raw s ≫ᵉ f = raw s ≫ᵉ f') : f = f' :=
  cover_cancel (s := Red.q s) (by rwa [Red.Cover,Red.b_q]) he

/-- Descent along a raw cover, tested on its fiber. -/
lemma descent {s : X ⟶ᵈ A} (hs : (Raw.b s).Sect)
    (h : raw (Raw.cut s) ≫ᵉ f = 0) :
    ∃ g, raw s ≫ᵉ g = f := by
  obtain ⟨B,r,t,c,p⟩ := f.rep
  obtain ⟨r,rfl⟩ := Red.surj r
  have cr : (Red.q (r ≫ᵈ s)).Cover := by
    rw [← Red.q_comp]
    exact c.comp (by rwa [Red.Cover, Red.b_q])
  obtain ⟨u,e⟩ := Raw.cut_map (s := r ≫ᵈ s) (t := s) r A.id (by simp)

  have z : Red.q (Raw.cut (r ≫ᵈ s)) ≫ʳ t = 0 := by
    apply of_inj
    rw [← of_comp, ← p.eq, ← assoc,of_comp,Red.q_comp,e,← raw_def,raw_post,
      assoc,h,comp_zero,of_zero]
  obtain ⟨_,good⟩ := (Red.cut_ker cr).good z
  obtain ⟨g,q,_⟩ := of_good cr good
  refine ⟨g,cover_cancel c ?_⟩
  rw [p.eq,← assoc,← raw_def,← raw_post,raw_def,q.eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Eff
