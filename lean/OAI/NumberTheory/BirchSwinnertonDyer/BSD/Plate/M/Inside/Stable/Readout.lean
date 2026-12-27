module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Realize

/-!
# Stable edge readout

A padded ghost representative gives an effective edge.
Just as for reading its Betti action, use generator coordinates;
but include a sign for the source pad.

We make this additive, by extending arbitrarily on each bidegree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z W : Obj} {p q r u v : Pad}

/-- The extension group for a readout of weight b. -/
abbrev Target (X Y : Obj) (b) := (H Y).Ext ((H X).twist b)

/-- With source pad sign. -/
def signed (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :=
  tw p.d (edge f)

/-- Coordinate transport from stable to padded edge. -/
def Reads {b : ℤ} (h : p.w + b = q.w) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (x : Target X Y b) :=
  Tr x (signed f) (addPad q Y) ((addPad p X).rise b q.w h)

variable {b : ℤ} {x : Target X Y b}

lemma rise_bij (X : Obj) (h : p.w + b = q.w) :
    Bijective ((addPad p X).rise b q.w h) := addPad_bij p X

lemma reads_exists (h : p.w + b = q.w) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    ∃ x, Reads h f x :=
  Tr.exists_left _ (rise_bij X h) _

section
variable {h : p.w + b = q.w} {f g : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧} {y : Target X Y b}

lemma Reads.unique (i : Reads h f x) (j : Reads h f y) : x = y :=
  Tr.left_eq i j (rise_bij X h)

lemma Reads.add (i : Reads h f x) (j : Reads h g y)
    (hf : see f = 0) (hg : see g = 0) :
    Reads h (f+g) (x+y) := by
  rw [Reads,signed,edge_add hf hg,tw_add]
  exact Tr.add i j

lemma Reads.upward (i : Reads h f x) (hf : see f = 0)
    (s : Fuse r p u) (t : Fuse r q v) (k : u.w + b = v.w) :
    Reads k (up s t f) x := by
  have pw : Tr (signed f) (tw u.d (edge (L r ◁ f))) (addPad r _) (addPad r _) := by
    rw [← s.d, add_comm, tw_add_apply]
    exact ((line r).edge_insert hf).sign p.d
  have z : see (up s t f) = 0 := by rw [← ghost_stamp,stamp_up,ghost_stamp]; exact hf
  have zl := ((line r).ghost_left_iff f).mpr hf
  have sq := (Tr.plain ..).mpr (edge_square z zl (hom_migrate (gather s X) (gather t Y) _))
  exact Tr.square i (sq.sign u.d) (see_bij (gather s X).hom) pw
    (by rw [zero_add,t.w]) (see_gather t Y) (see_gather s X)

end

/-! ## On pure ghosts -/

def Witness (d : Grid) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (z : X ⟶ˢ Y) (x : Target X Y b) :=
  q.pt - p.pt = d ∧ stamp f = z ∧ see f = 0 ∧ ∃ h, Reads h f x

def Value (d : Grid) (z : X ⟶ˢ Y) (x : Target X Y b) :=
  ∃ p q, ∃ f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧, Witness d f z x

variable {d : Grid} {z w : X ⟶ˢ Y} {y : Target X Y b}

lemma Witness.rise {f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧} (i : Witness d f z x)
    (h : Rise p q u v) :
    ∃ g : X ⟦ᵖ u⟧ ⟶ Y ⟦ᵖ v⟧, Witness d g z x := by
  obtain ⟨r,s,t⟩ := rise_split h
  obtain ⟨e,rfl,j,k,l⟩ := i
  have k' : u.w + b = v.w := by rw [← s.w,add_assoc,k,t.w]
  exact ⟨up s t f,h.deg.symm.trans e,stamp_up ..,
    by rw [← ghost_stamp,stamp_up,ghost_stamp]; exact j,
    k',l.upward j s t k'⟩

lemma Value.join (i : Value d z x) (j : Value d w y) :
    ∃ p q, ∃ f g : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧, Witness d f z x ∧ Witness d g w y := by
  obtain ⟨_,_,_,i⟩ := i
  obtain ⟨_,_,_,j⟩ := j
  obtain ⟨p,q,s,t⟩ := Rise.common (i.1.trans j.1.symm)
  obtain ⟨f,h⟩ := i.rise s
  obtain ⟨g,k⟩ := j.rise t
  exact ⟨p,q,f,g,h,k⟩

lemma Value.add (i : Value d z x) (j : Value d w y) :
    Value d (z+w) (x+y) := by
  obtain ⟨_,_,f,g,⟨e,rfl,h,l,r⟩,-,rfl,k,_,t⟩ := i.join j
  exact ⟨_,_,f+g,e,map_add ..,by rw [map_add,h,k,zero_add],l,r.add t h k⟩

lemma Value.unique (i : Value d z x) (j : Value d z y) : x = y := by
  obtain ⟨_,_,_,_,⟨-,rfl,-,_,r⟩,-,e,-,_,t⟩ := i.join j
  obtain rfl := stamp_inj e
  exact r.unique t

lemma value_exists (e : d.2 = b) (k : Pure d z) (h : pull z = 0) :
    ∃ x : Target X Y b, Value d z x := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr k
  have l : p.w + b = q.w := by rw [← e,Prod.snd_sub]; exact add_sub_cancel ..
  obtain ⟨x,i⟩ := reads_exists l f
  exact ⟨x,p,q,f,rfl,rfl,(ghost_stamp _).mp h,l,i⟩

/-! ## Additive extension -/

lemma extend (X Y : Obj) (b : ℤ) (d : Grid) :
    ∃ m : (X ⟶ˢ Y) →+ Target X Y b,
      d.2 = b → ∀ z, Pure d z → pull z = 0 → Value d z (m z) := by
  by_cases e : d.2 = b
  swap
  · exact ⟨0,fun h => (e h).elim⟩
  let K : Submodule ℚ (X ⟶ˢ Y) :=
   { carrier := {z | Pure d z ∧ pull z = 0}
     add_mem' := fun i j => ⟨Band.Pure.add i.1 j.1, by rw [map_add,i.2,j.2,zero_add]⟩
     zero_mem' := ⟨map_zero _,map_zero _⟩
     smul_mem' := fun r _ i => ⟨Band.Pure.smul i.1 r, by rw [map_rat_smul,i.2,smul_zero]⟩ }
  choose f hf using fun z : K => value_exists e z.prop.1 z.prop.2
  let g := AddMonoidHom.mk' f fun z w => (hf (z+w)).unique ((hf z).add (hf w))
  obtain ⟨m,t⟩ := g.toRatLinearMap.exists_extend
  refine ⟨m.toAddMonoidHom,fun _ z i j => ?_⟩
  let w : K := ⟨z,i,j⟩
  have l : m.toAddMonoidHom z = f w := DFunLike.congr_fun t w
  rw [l]; exact hf w

private lemma readout_exists (b : ℤ) :
    ∃ m : (X ⟶ˢ Y) →+ Target X Y b,
      ∀ {p q} (h : p.w + b = q.w) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧), see f = 0 →
        Reads h f (m (stamp f)) := by
  choose g hg using extend X Y b
  obtain ⟨m,hm⟩ := (hom X Y).by_graph (fun d z x => Pure d z ∧ g d z = x)
    (fun _ _ i => ⟨_,i,rfl⟩)
    (fun i j => i.2.symm.trans j.2)
    (fun i j => ⟨Band.Pure.add i.1 j.1,by rw [map_add,i.2,j.2]⟩)
    (fun i => i.1)
  refine ⟨m,?_⟩
  intro p q h f k
  rw [hm ⟨pure f,rfl⟩]
  have e : (q.pt-p.pt).2 = b := by
    change q.w-p.w=b
    omega
  obtain ⟨x,r⟩ := reads_exists h f
  rwa [(hg _ e _ (pure f) ((ghost_stamp _).mpr k)).unique
    (show Value _ _ x from ⟨p,q,f,rfl,rfl,k,h,r⟩)]

@[no_expose] def readout (b : ℤ) : (X ⟶ˢ Y) →+ Target X Y b :=
  (readout_exists b).choose

lemma reads (h : p.w + b = q.w) {f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧} (k : see f = 0) :
    Reads h f (readout b (stamp f)) :=
  (readout_exists b).choose_spec h f k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
