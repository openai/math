module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Gap

/-!
# Assemble solid subquotients

A directed family of subquotients becomes an increasing family
of submodules, via a single common kernel. We take just the union
of the images to retain the Loc property.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

/-- Transition of pairs (numerator, kernel). -/
structure Reflects (p k q l : Submodule E.R X) : Prop where
  up : p ≤ q
  inker : k ≤ l
  back : p ⊓ l ≤ k

theorem Reflects.trans {p k q l r m : Submodule E.R X}
    (h : Reflects p k q l) (g : Reflects q l r m) : Reflects p k r m :=
  ⟨h.up.trans g.up, h.inker.trans g.inker,
    fun _ x => h.back ⟨x.1,g.back ⟨h.up x.1,x.2⟩⟩⟩

theorem Reflects.refl (p k : Submodule E.R X) : Reflects p k p k :=
  ⟨le_rfl,le_rfl,inf_le_right⟩

structure Steps (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] where
  I : Type
  ne : Nonempty I
  p : I → Submodule E.R X
  k : I → Submodule E.R X
  sub (i) : k i ≤ p i
  both (i j) : ∃ l, Reflects (p i) (k i) (p l) (k l) ∧ Reflects (p j) (k j) (p l) (k l)
  solid (i) : Solid (p i)
  shut (i) : Shut (k i)

namespace Steps

variable (S : Steps E X)

def dom : Submodule E.R X := ⨆ i, S.p i

def core : Submodule E.R X := ⨆ i, S.k i

theorem directed : Directed (· ≤ ·) S.p :=
  fun i j => let ⟨_,h,g⟩ := S.both i j; ⟨_,h.up,g.up⟩

theorem directed_ker : Directed (· ≤ ·) S.k :=
  fun i j => let ⟨_,h,g⟩ := S.both i j; ⟨_,h.inker,g.inker⟩

theorem core_le : S.core ≤ S.dom := iSup_mono S.sub

theorem inDom (i) : S.p i ≤ S.dom := le_iSup _ i

theorem reflects (i) : Reflects (S.p i) (S.k i) S.dom S.core where
  up := S.inDom i
  inker := le_iSup _ i
  back := by
    rintro x ⟨hp,hc⟩
    have := S.ne
    obtain ⟨j,hk⟩ := (Submodule.mem_iSup_of_directed _ S.directed_ker).mp hc
    obtain ⟨_,h,g⟩ := S.both i j
    exact h.back ⟨hp,g.inker hk⟩

/-- Opaque to keep downstream spaces' typeclasses simple. -/
structure Pot where
  Y : Type
  [add : AddCommGroup Y]
  [moduleY : Module E.R Y]
  send : S.dom →ₗ[E.R] Y
  surj : Function.Surjective send
  zero (x) : send x = 0 ↔ x.val ∈ S.core

attribute [instance] Pot.add Pot.moduleY

opaque pot : Pot S := {
  Y := S.dom ⧸ (S.core.comap S.dom.subtype)
  send := Submodule.mkQ _
  surj := Submodule.mkQ_surjective _
  zero := fun _ => Submodule.Quotient.mk_eq_zero _
}

abbrev space := S.pot.Y

def pass (v : Submodule E.R X) : Submodule E.R S.space :=
  (v.comap S.dom.subtype).map S.pot.send

variable {v w : Submodule E.R X}

theorem pass_mono : Monotone S.pass :=
  fun _ _ h => Submodule.map_mono (Submodule.comap_mono h)

theorem pass_zero (hv : v ≤ S.core) : S.pass v = ⊥ := by
  apply le_bot_iff.mp
  rintro x ⟨y,hy,h⟩
  exact h.symm.trans ((S.pot.zero _).mpr (hv hy))

@[simp] theorem pass_bot : S.pass ⊥ = ⊥ := S.pass_zero bot_le

def incl (h : v ≤ S.dom) : v →ₗ[E.R] S.space :=
  S.pot.send.comp (Submodule.inclusion h)

theorem incl_zero (h : v ≤ S.dom) (x : v) :
    S.incl h x = 0 ↔ x.val ∈ S.core :=
  S.pot.zero _

theorem range (h : v ≤ S.dom) : (S.incl h).range = S.pass v :=
  Submodule.ext fun _ => ⟨by
    rintro ⟨x,rfl⟩
    exact ⟨⟨_,h x.2⟩,x.2,rfl⟩,by
    rintro ⟨x,hx,g⟩
    exact ⟨⟨x,hx⟩,g⟩⟩

theorem incl_mem (h : v ≤ S.dom) (x : v) : S.incl h x ∈ S.pass v :=
  ⟨⟨_,h x.2⟩,x.2,rfl⟩

theorem pass_sup (h : v ≤ S.dom) (w) : S.pass (v ⊔ w) = S.pass v ⊔ S.pass w := by
  refine le_antisymm ?_ (sup_le (S.pass_mono le_sup_left) (S.pass_mono le_sup_right))
  rintro x ⟨⟨_,hy'⟩,hy,e⟩
  obtain ⟨m,hm,n,hn,rfl⟩ := Submodule.mem_sup.mp hy
  refine Submodule.mem_sup.mpr ⟨_, S.incl_mem h ⟨m,hm⟩,_,?_, add_sub_cancel _ _⟩
  have hd : n ∈ S.dom := by
    rw [← add_sub_cancel_left m n]
    exact S.dom.sub_mem hy' (h hm)
  refine ⟨⟨n,hd⟩,hn,?_⟩
  rw [← e, eq_sub_iff_add_eq, add_comm]
  exact (map_add S.pot.send ⟨_,h hm⟩ _).symm

theorem pass_back (i) (w : Submodule E.R X) (hk : S.k i ≤ w) (h : w ≤ S.p i)
    {x : S.space} {y : S.dom} (hy : y.val ∈ S.p i) (he : S.pot.send y = x)
    (hx : x ∈ S.pass w) : y.val ∈ w := by
  obtain ⟨z,hz,e⟩ := hx
  have d : (y-z).val ∈ S.k i := by
    apply (S.reflects i).back
    refine ⟨(S.p i).sub_mem hy (h hz), (S.pot.zero _).mp ?_⟩
    rw [map_sub, he, e, sub_self]
  rw [← sub_add_cancel y.val z.val]
  exact w.add_mem (hk d) hz

theorem pass_inter (i) (hv : v ≤ S.p i) (hk : S.k i ≤ w) (h : w ≤ S.p i) :
    S.pass v ⊓ S.pass w ≤ S.pass (v ⊓ w) := by
  rintro x ⟨⟨y,hy,e⟩,hx⟩
  exact ⟨y,⟨hy,S.pass_back i w hk h (hv hy) e hx⟩,e⟩

theorem pass_gap (i) (hk : S.k i ≤ w) (h : w ≤ S.p i) :
    gap (S.pass (S.p i)) (S.pass w) = gap (S.p i) w := by
  have c : (S.pass w).comap (S.incl (S.inDom i)) = w.comap (S.p i).subtype :=
    Submodule.ext fun y => ⟨S.pass_back i w hk h (y := ⟨_,S.inDom _ y.2⟩) y.2 rfl,
      fun hy => ⟨⟨_,S.inDom _ y.2⟩,hy,rfl⟩⟩
  rw [← S.range (S.inDom i), LinearMap.range_eq_map, gap_map, c,
      ← gap_map, ← LinearMap.range_eq_map, Submodule.range_subtype]

private theorem solid_ran {Y : Type} [AddCommGroup Y] [Module E.R Y] (h : E.Stone X) (f : X →ₗ[E.R] Y)
    (hf : E.Compact (f.ker : Set X)) : Solid f.range :=
  h.of_ker f.rangeRestrict (LinearMap.surjective_rangeRestrict _) (by simpa)

theorem pass_solid (i) : Solid (S.pass (S.p i)) := by
  let f := S.incl (S.inDom i)
  have ker : f.ker = (S.k i).comap (S.p i).subtype :=
    Submodule.ext fun x => (S.incl_zero _ _).trans
      ⟨fun hx => (S.reflects i).back ⟨x.2,hx⟩, fun hx => (S.reflects i).inker hx⟩
  rw [← S.range (S.inDom i)]
  refine solid_ran (S.solid i).stone f ?_
  rw [ker]
  exact S.shut i (S.solid i).stone (S.p i).subtype

theorem cover (x : S.space) : ∃ i, x ∈ S.pass (S.p i) := by
  have := S.ne
  obtain ⟨y,e⟩ := S.pot.surj x
  obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed _ S.directed).mp y.2
  exact ⟨i,y,hi,e⟩

instance : Loc E S.space :=
  .of_cover _ S.pass_solid
    (fun i j => let ⟨_,a,b⟩ := S.directed i j; ⟨_,S.pass_mono a,S.pass_mono b⟩) S.cover

theorem solid_pass (h : Solid v) (hv : v ≤ S.dom) : Solid (S.pass v) := by
  rw [← S.range hv]
  exact solid_range h.stone _

end Steps
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
