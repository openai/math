module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Paid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Grows.Trim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Baste
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.TimeTree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.Orchard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.Hallmark


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 _root_.CategoryTheory CategoryTheory Foundry

variable (R : Realization) [R.World]

@[expose] public section

/-- Both signs of the designated sequences. -/
def Flags (H : Request → Prop) : Prop :=
  ∀ (a b c : Primary) {i : a.obj ⟶ b.obj} {p : b.obj ⟶ c.obj}
    (d : Coeff.Designated i p),
      H ((Rod.design a b c d).Suite R) ∧
      H ((Rod.design a b c d).back.Suite R)

def SeedLetters (H : Request → Prop) : Set Letter :=
  {a | H (Solo R (twig a))}

/-- Seed on one of the styles in this pantry. -/
def Stock (P : Pantry) (q : Request) : Prop :=
  ∃ s, Green (P.style s).Allows q

/-- Permissible price for a letter. -/
def Price (P : Pantry) (a : Letter) (k : ℝ) : Prop :=
  a.poleHeight < k ∧ ∃ g < k, ∃ s, Grows (P.style s).Allows g (Solo R (twig a))

variable {R} {H H' : Request → Prop} {L : Model R}

structure Honors (H : Request → Prop) (L : Model R) : Prop where
  accepts : SeedLetters R H ⊆ L.alphabet
  pay {a b c : Letter} (q : Stem a b c) :
    q.Serial → H (q.Suite R) → q.Paid L
  exact : Flags R H → L.exact

lemma Honors.full (h : Honors H L) (seeds : ∀ a, a ∈ SeedLetters R H) (flags : Flags R H) :
    L.Full :=
  ⟨Set.eq_univ_of_forall (fun a => h.accepts (seeds a)), h.exact flags⟩

lemma Honors.weaken (h : Honors H L) (f : ∀ P, H' P → H P) :
    Honors H' L where
  accepts := fun _ ha => h.accepts (f _ ha)
  pay q s t := h.pay q s (f _ t)
  exact e := h.exact (fun a b c _ _ d => (e a b c d).imp (f _) (f _))

end

variable {P : Pantry} {M N : ModelPlan}

private lemma budget (P : Pantry) (a : Letter) (k : ℝ) :
    ∃ x : ℝ, a.poleHeight < x ∧ (Price R P a k → x = k) ∧
      (a ∈ SeedLetters R (Stock P) → Price R P a x) := by
  by_cases h : Price R P a k
  · exact ⟨k,h.1,fun _ => rfl,fun _ => h⟩
  by_cases s : a ∈ SeedLetters R (Stock P)
  · obtain ⟨r,g,t⟩ := s
    obtain ⟨x,w⟩ := exists_gt (max a.poleHeight g)
    obtain ⟨u,v⟩ := max_lt_iff.mp w
    exact ⟨x,u,fun j => (h j).elim,fun _ => ⟨u,g,v,r,t⟩⟩
  exact ⟨_,lt_add_one _,fun j => (h j).elim,fun i => (s i).elim⟩

private lemma template (P : Pantry) (k : Letter → ℝ) :
    ∃ N : ModelPlan, Stove R P N ∧
      SeedLetters R (Stock P) ⊆ N.alphabet ∧
      (N.exact ↔ Flags R (Stock P)) ∧
      (∀ a, Price R P a (k a) → N.cost a = k a) := by
  choose x hx p t using fun a => budget R P a (k a)
  let N := { P.roots with
    alphabet := SeedLetters R (Stock P)
    cost := x
    paysCost := hx
    exact := Flags R (Stock P) }
  refine ⟨N,fun a ha => ⟨ha,?_⟩, le_rfl,Iff.rfl,p⟩
  obtain ⟨_,g,gx,r,gg⟩ := t a ha
  refine ⟨max g 0, max_lt gx (N.cost_pos a), r, ?_⟩
  change Germ.Offers R (P.style r).Allows a 0 _
  exact Grows.offers ((gg.mono (le_max_left ..)).imp (fun _ ⟨z⟩ => ⟨z,z.zero z⟩)) (le_max_right ..)

private lemma payment (h : Stove R P N)
    (f : SeedLetters R (Stock P) ⊆ N.alphabet)
    {F : Orchard P} {C : Catalog R (F.layer ⊤ N) ⊤} (u : C.Pure)
    {a b c : Letter} (q : Stem a b c) (s : q.Serial)
    (j : Stock P (q.Suite R)) :
    q.PaidOn C := by
  obtain ⟨d,⟨k⟩⟩ := s.carousel
  obtain ⟨r,j⟩ := j
  have w : Green (P.style r).Allows (Plays R (twig d) k.d.matrix) := j.imp fun _ => k.wind (twig d)
  have i (e : Letter) (g : Green (P.style r).Allows (Solo R (twig e))) : e ∈ N.alphabet := f ⟨r,g⟩
  have dm := i d (w.imp fun _ ⟨z,_⟩ => ⟨z⟩)
  obtain ⟨g,t⟩ := w
  exact h.pay u q k
    (i a (j.imp fun _ ⟨x,_⟩ => ⟨x⟩))
    (i b (j.imp fun _ ⟨_,y,_⟩ => ⟨y⟩))
    (i c (j.imp fun _ ⟨_,_,z,_⟩ => ⟨z⟩))
    dm ((t.mono (le_max_left ..)).offers (le_max_right ..))

/-- Model for all seeded letters at the proposed prices (if permissible,
letter by letter), honoring the seeded sequences. Costs for showing
sequence exactness can temporarily be higher. -/
private theorem master_on (F : Orchard P) (k : Letter → ℝ) :
    ∃ L : Model R, L.axes = F.axes ⊤ ∧ L.pool = F.pool ⊤ ∧
      Honors (Stock P) L ∧
      (∀ a, Price R P a (k a) → L.cost a = k a) := by
  obtain ⟨N,h,f,e,v⟩ := template R P k
  obtain ⟨C,u⟩ := (h.cast_top (F := F)).catalog
  have ex : C.Extra := u.extra fun _ _ g => {
    plus := fun a b c _ _ d =>
      (payment R h f u (Rod.design a b c d) ⟨rfl,rfl⟩ (e.mp g a b c d).1).exact
    minus := fun a b c _ _ d x t w ha hb hc =>
      (payment R h f u (Rod.design a b c d).back ⟨rfl,rfl⟩
        (e.mp g a b c d).2).exact x t w hc hb ha }
  refine ⟨Model.ofModelData ⟨C,ex⟩, rfl,rfl,⟨f,?_,e.mpr⟩,v⟩
  intro a b c q s j
  rw [Rod.Paid,Model.catalog_ofModelData]
  exact payment R h f u q s j

public theorem master (P : Pantry) (k : Letter → ℝ) :
    ∃ L : Model R, L.toModelPlan.Fits P.roots ∧ Honors (Stock P) L ∧
      (∀ a, Price R P a (k a) → L.cost a = k a) := by
  obtain ⟨F⟩ := P.orchard
  obtain ⟨L,a,p,h,v⟩ := master_on R F k
  have g := F.fits_roots (N := P.roots)
  exact ⟨L,⟨by rw [a]; exact g.axes, by rw [a,p]; exact g.pool⟩,h,v⟩

/-- Model honoring all seeds offered over any rich pool system. -/
public theorem grand (m : M.Rich) :
    ∃ L : Model R, M.Fits L.toModelPlan ∧ Honors Evergreen L := by
  obtain ⟨N,n,G,d⟩ := m.grow
  obtain ⟨F,v⟩ := orchard_of_forest G
  have g k := (d k).trans (v k)
  obtain ⟨L,a,p,h,_⟩ := master_on R F (fun _ => 0)
  exact ⟨L, ⟨by rw [a]; exact (g M).axes, by rw [p]; exact (g M).pool⟩,
    h.weaken (fun _ t => ⟨0,t N n⟩)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
