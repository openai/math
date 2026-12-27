module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Credit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Reads

/-!
# Descending slides to slots
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.SharedCat.Sat

open QSlot
open scoped Cut
open CategoryTheory Limits

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C]
variable {F G : T ⥤ C} {d e : T} {p q : Cut T} {ps qs : List (Cut T)}

section
variable [Preadditive C] [HasCokernels C]

lemma Credit.descend_advance
    (cp : Credit (QSlot G ps) (e-d)) (cq : Credit (QSlot G qs) (e-d))
    (f : Sat (QSlot F ps) (QSlot G ps) d)
    (hF : Restr F ps qs) (hG : Restr G ps qs) :
    (f.advance e).descend hF hG = (f.descend hF hG).advance e :=
  let ⟨_,hr,h⟩ := cq.exists_regular
  cq.eq_of_refines ((cp.refines f h).descend hF hG) hr

lemma Slides.descend (h : Slides (QSlot F ps) d p) (hF : Restr F ps qs) :
    Slides (QSlot F qs) d p := by
  have := h.refines.descend hF hF
  rw [descend_id] at this
  exact ⟨_,this⟩

end

variable [Abelian C]

/-- Slot-pair usage: r edge, p pin, q guard. -/
lemma Credit.of_pair {r : Cut T} (hp : Regular F [r,p]) (hq : Killed (QSlot F [r,p]) q) :
    Credit (QSlot F [r]) ((q : T) - p) := by
  have hs := List.Perm.swap r p []
  have h := (hp.subperm hs.subperm).head
  exact (Slides.of_killed h
    ((hq.res (killed_of_subset _ hs.symm.subset)).of_iso (appendIso _ [p] [r]))).credit h

end BSD.SharedCat.Sat
end

/-!
# Saturated arrows on slots for two different marks

If two arrow grades d,e are compatible ("agree" on common
components), one induces the arrow of grade d on slots p→q
when e−d ≤ p−q. In particular for advances.
-/

@[expose] public noncomputable section

namespace BSD.SharedCat.Sat

open CategoryTheory Limits QSlot
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C]
variable {F G H : T ⥤ C} {d e : T} {p q : Cut T}
variable {f : Sat F G d} {g : Sat F G e}

/-- Agreement on all common components. -/
def Agrees (f : Sat F G d) (g : Sat F G e) : Prop :=
  ∀ x y h k, f.app x y h = g.app x y k

namespace Agrees

@[refl, simp] lemma refl (f : Sat F G d) : f.Agrees f := fun _ _ _ _ => rfl

@[symm] lemma symm (h : f.Agrees g) : g.Agrees f := fun _ _ k _ => (h _ _ _ k).symm

lemma eq {f' : Sat F G d} (h : f.Agrees f') : f = f' := Sat.ext fun _ _ k => h _ _ k k

lemma eq_relax (h : f.Agrees g) (le : d ≤ e) : f.relax le = g :=
  Sat.ext fun _ _ _ => h _ _ _ _

@[reassoc]
lemma square (h : f.Agrees g) {x y x' y'} (i : x ⟶ x') (j : y ⟶ y')
    (a b) : f.app x y a ≫ G.map j = F.map i ≫ g.app x' y' b := by
  rw [f.post,g.pre]
  exact h ..

lemma prepend (h : f.Agrees g) (a : H ⟶ F) : (f.prepend a).Agrees (g.prepend a) :=
  fun x y _ k => by rw [prepend_app,prepend_app,h x y _ k]

lemma append (h : f.Agrees g) (a : G ⟶ H) : (f.append a).Agrees (g.append a) :=
  fun x y _ k => by rw [append_app,append_app,h x y _ k]

lemma map {D : Type*} [Category* D] (h : f.Agrees g) (K : C ⥤ D) :
    (f.map K).Agrees (g.map K) :=
  fun _ _ a b => congrArg K.map (h _ _ a b)

end Agrees

section
variable [HasZeroMorphisms C]

lemma Credit.agrees (h : Credit G (e-d)) (f : Sat F G d) :
    (f.advance e).Agrees f :=
  fun _ _ => h.advance_eq f

lemma Credit.agrees₂ {e' : T} (h : Credit G (e-d)) (k : Credit G (e'-d)) (f : Sat F G d) :
    (f.advance e).Agrees (f.advance e') :=
  fun _ _ => h.app_mono k f

end

variable [Preadditive C] [HasCokernels C]

/-- f snips if it induces a homogeneous arrow on slots p to q. -/
def Snips (f : Sat F G d) (p q : Cut T) : Prop :=
  ∃ k : Sat (QSlot F [p]) (QSlot G [q]) d,
    ∀ x y h, (π F [p]).app x ≫ k.app x y h = f.app x y h ≫ (π G [q]).app y

open Classical in
def snip (f : Sat F G d) (p q : Cut T) : Sat (QSlot F [p]) (QSlot G [q]) d :=
  if h : f.Snips p q then h.choose else 0

namespace Snips

@[reassoc]
lemma comm (hf : f.Snips p q) (x y h) :
    (π F [p]).app x ≫ (f.snip p q).app x y h = f.app x y h ≫ (π G [q]).app y := by
  rw [snip,_root_.dite_eq_left hf]
  exact hf.choose_spec ..

lemma eq (k : Sat (QSlot F [p]) (QSlot G [q]) d)
    (h : ∀ x y h, (π F [p]).app x ≫ k.app x y h = f.app x y h ≫ (π G [q]).app y) :
    f.snip p q = k := by
  have hf : f.Snips p q := ⟨k,h⟩
  ext x y h'
  rw [← cancel_epi ((π F [p]).app x),hf.comm,h]

lemma relax (hf : f.Snips p q) (le : d ≤ e) :
    (f.relax le).Snips p q :=
  ⟨(f.snip p q).relax le,fun _ _ _ => hf.comm ..⟩

lemma relax_snip (hf : f.Snips p q) (le : d ≤ e) :
    (f.snip p q).relax le = (f.relax le).snip p q :=
  Eq.symm (eq _ fun _ _ _ => hf.comm ..)

lemma same (f : Sat F G d) (p : Cut T) : f.Snips p p := ⟨_,π_qslot f _⟩

lemma of_kills (hf : ∀ x y h,
    inc F p x ≫ f.app x y h ≫ (π G [q]).app y = 0) : f.Snips p q :=
  have hk : ∀ x y h, Kills F [p] ((f.append (π G [q])).app x y h) :=
    fun x y h _ hp => List.mem_singleton.mp hp ▸ hf x y h
  ⟨_,π_descSat _ _ hk⟩

lemma of_killed (hf : Killed (QSlot G [q]) p) (f : Sat F G d) :
    f.Snips p q :=
  of_kills (fun _ _ _ => hf.comp_zero (f.append (π G [q])) ..)

lemma comp {r : Cut T} {k : Sat G H e} (hf : f.Snips p q) (hg : k.Snips q r) :
    (f.comp k).Snips p r := by
  refine ⟨(f.snip p q).comp (k.snip q r), fun _ _ _ => ?_⟩
  rw [comp_app',comp_app',hf.comm_assoc,hg.comm,Category.assoc]

end Snips

@[simp] lemma snip_same (f : Sat F G d) (p : Cut T) :
    f.snip p p = f.qslot [p] :=
  Snips.eq _ (π_qslot f _)

lemma Agrees.snip (h : f.Agrees g) (hf : f.Snips p q) (hg : g.Snips p q) :
    (f.snip p q).Agrees (g.snip p q) := by
  intro x y a b
  rw [← cancel_epi ((π F [p]).app x),hf.comm,hg.comm,h x y a b]

lemma Agrees.snips (h : f.Agrees g) (le : e + q ≤ d + p) :
    f.Snips p q := by
  apply Snips.of_kills
  intro x y hxy
  have le' : x - p + e ≤ y - q := by
    rw [sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, add_assoc]
    exact (add_le_add_right le _).trans (by rw [← add_assoc]; exact add_le_add_left hxy _)
  rw [← h.symm.square_assoc (homOfLE _) (homOfLE (sub_le_self y q.2)) le']
  rw [π_kills _ _ _ q (by simp), Limits.comp_zero]

lemma Credit.snips {e' : T} (h : Credit G (e-d)) (k : Credit G (e'-d)) (f : Sat F G d)
    (le : e' + q ≤ e + p) : (f.advance e).Snips p q :=
  (h.agrees₂ k f).snips le

lemma Agrees.descend {ps qs : List (Cut T)} {f : Sat (QSlot F ps) (QSlot G ps) d}
    {g : Sat (QSlot F ps) (QSlot G ps) e} (h : f.Agrees g)
    (hF : Restr F ps qs) (hG : Restr G ps qs) :
    (f.descend hF hG).Agrees (g.descend hF hG) := by
  intro x y a b
  rw [← cancel_epi ((res _ _ _ hF).app x),res_descend,res_descend,h x y a b]

lemma Agrees.qslot (h : f.Agrees g) (ps : List (Cut T)) :
    (f.qslot ps).Agrees (g.qslot ps) := by
  intro x y a b
  rw [← cancel_epi ((π F ps).app x),π_qslot,π_qslot,h x y a b]

end BSD.SharedCat.Sat
end

end OAI.NumberTheory.BirchSwinnertonDyer
