module

public import OAI.NumberTheory.BSD.C02.Mosaic.Replica

/-!
# Packing and array operations in replicas

* An induction principle on mixed points that reduces to
  arrays, using binary sums and onto incidences.
* Packed points are joins of pushes.
* Block stacks on arrays are precisely packings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G
open Shape

namespace Tiles
variable {F : Frame} (T : Tiles F) {x : Shape F}
  {ι : Type} {a : ι → Shape F} {d : ∀ i, Inc (a i) x}

section
variable (P : ∀ x, T.Pt x → Prop)
    (pairP : ∀ x y p q, P x p → P y q → P _ (T.pair p q))

include pairP

theorem pack_some (hd : Cover d) (p : ∀ i, T.Pt (a i)) (hp : ∀ i, P _ (p i))
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ (y : Shape F) (e : Inc y x) (q : T.Pt y), P _ q ∧
      (∀ k, k ∈ Set.range e.idx ↔ ∃ i ∈ s, k ∈ Set.range (d i).idx) ∧
      (∀ w, T.A.run e.pr w ∈ T.enc q ↔ ∀ i ∈ s, T.A.run (d i).pr w ∈ T.enc (p i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨_,d i,p i,hp i,by simp,by simp⟩
  | cons i s hi hs ih =>
      obtain ⟨y,e,q,hq,range,mem⟩ := ih
      have h (a b) : (d i).idx a ≠ e.idx b := by
        obtain ⟨j,hj,c,hc⟩ := (range _).mp ⟨b,rfl⟩
        rw [← hc]; exact hd.disj i j (by rintro rfl; contradiction) a c
      refine ⟨_,Inc.lr (d i) e h,T.pair (p i) q,pairP _ _ _ _ (hp i) hq,?_,?_⟩
      · intro k
        simp only [Finset.mem_cons,or_and_right,exists_or,exists_eq_left, ← range]
        constructor
        · rintro ⟨b|b,rfl⟩
          · exact .inl ⟨b,rfl⟩
          · exact .inr ⟨b,rfl⟩
        · rintro (⟨b,rfl⟩|⟨b,rfl⟩)
          · exact ⟨.inl b,rfl⟩
          · exact ⟨.inr b,rfl⟩
      · intro w
        rw [T.enc_pair,Assign.mem_prod,Assign.fst,Assign.snd,
          ← T.A.run_seq, ← T.A.run_seq, ← Inc.pr_trans, ← Inc.pr_trans,
          Inc.inl_lr,Inc.inr_lr,mem]
        simp

variable (moveP : ∀ x y (e : Inc x y) (he : e.Onto) p, P x p → P y (T.move he p))

include moveP

theorem pack_all [Fintype ι] (hd : Cover d) (p : ∀ i, T.Pt (a i)) (hp : ∀ i, P _ (p i)) :
    P x (T.pack hd p) := by
  have := hd.nonempty
  obtain ⟨y,e,q,hq,range,mem⟩ := T.pack_some P pairP hd p hp _ Finset.univ_nonempty
  have he : e.Onto := by
    intro k
    obtain ⟨i,l,rfl⟩ := hd.cover k
    exact (range _).mpr ⟨i,Finset.mem_univ _,l,rfl⟩
  have : T.pack hd p = T.move he q := by
    apply T.enc_injective
    ext w
    rw [mem_pack,mem_move,mem]
    simp
  rw [this]
  exact moveP y x e he q hq

theorem from_array (arr : ∀ I a p, P (array I a) p) (x : Shape F) (p : T.Pt x) : P x p := by
  obtain ⟨p,rfl⟩ := T.pack_surjective (Chart.base_maximal x) p
  exact T.pack_all P pairP moveP _ p (fun i => arr ..)

end

section
variable [Fintype ι] [T.Projective] [T.Bounds] [T.Mixing]

theorem pack_le_iff (hd : Cover d) (p : ∀ i, T.Pt (a i)) (q : T.Pt x) :
    T.pack hd p ≤ q ↔ ∀ i, T.push (d i).hom (p i) ≤ q := by
  simp only [← T.enc_le,T.enc_pack,T.enc_push]
  constructor
  · rintro h i _ ⟨w,hw,rfl⟩
    exact h ((T.A.mem_blocks_inc ..).mpr hw)
  · intro h w hw
    have e := T.A.run_id w
    rw [← hd.total,map_sum,LinearMap.sum_apply] at e
    rw [← e]
    refine Submodule.sum_mem _ (fun i _ => h i ⟨_,(T.A.mem_blocks ..).mp hw i,?_⟩)
    rw [T.A.run_seq]

theorem pack_eq_sup (hd : Cover d) (p : ∀ i, T.Pt (a i)) :
    T.pack hd p = Finset.univ.sup fun i => T.push (d i).hom (p i) := by
  apply eq_of_forall_ge_iff
  simp [pack_le_iff]

end

end Tiles

namespace Tiles
variable {F : Frame} (T : Tiles F) {I J : Slots} {a b : Atom F}

def slot (a : Atom F) (J : Slots) (i : I) : Inc (array J a) (array (I.prod J) a) where
  idx := ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩
  mv _ := .refl a

theorem slot_cover (a : Atom F) (I J : Slots) : Cover (slot (I:=I) a J) where
  disj _ _ ne _ _ h := ne (congrArg Prod.fst h)
  cover k := ⟨k.1,k.2,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem single_block (p : I → T.row a J) :
    T.single ((T.row a).block p) =
      T.pack (slot_cover a I J) (fun i => T.single (p i)) := by
  apply T.enc_injective
  ext w
  rw [T.mem_pack,T.enc_single,(T.code a).block]
  refine forall_congr' fun i => ?_
  have e : T.A.run (slot a J i).pr w = fun j => w (i,j) := by
    funext j
    rw [T.A.run_pr]
    simp [slot]
  rw [e,T.enc_single]

variable [T.Ready]

theorem single_mix (g : I.GLQ) (p : T.row a I) :
    T.single (Mixing.mix g p) = T.push (mixer a g) (T.single p) := by
  apply T.enc_injective
  rw [T.enc_single,Mixing.enc,T.enc_push,T.enc_single]
  rw [show T.A.run (mixer a g) = _ from LinearMap.ext (T.A.run_mixer a g)]

theorem single_ctrl (u : I → Atom.Move a b) (p : T.row a I) :
    T.single (T.ctrl u p) = T.push (send (x:=array I a) (y:=array I b) (fun i => i) u) (T.single p) := by
  let d : Inc (array I a) (array I b) := ⟨.refl I,u⟩
  change _ = T.push d.hom _
  have h : d.Onto := fun i => ⟨i,rfl⟩
  rw [T.push_move h]
  apply T.enc_injective
  ext w
  rw [T.mem_move,T.enc_single,T.enc_single,T.code_ctrl]
  rw [show T.A.run d.pr w = _ from funext (T.A.run_pr d w)]
  rfl

theorem single_perm (e : I ≃ J) (p : T.row a I) :
    T.single ((T.row a).perm e p) = T.push (send e (fun _ => .refl a)) (T.single p) := by
  let d : Inc (array I a) (array J a) := ⟨e.toEmbedding,fun _ => .refl a⟩
  change _ = T.push d.hom _
  have h : d.Onto := e.surjective
  rw [T.push_move h]
  apply T.enc_injective
  ext w
  rw [T.mem_move,T.enc_single,T.enc_single,(T.code a).perm]
  rw [show T.A.run d.pr w = fun i => w (e i) from funext fun i => by rw [T.A.run_pr]; simp [d]]

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
