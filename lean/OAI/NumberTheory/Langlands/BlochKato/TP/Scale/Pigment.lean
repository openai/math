module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

/-!
# Pure subspaces; taking windows of subspaces and quotients
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

variable {R : Type} [Ring R]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {X : Type} [AddCommGroup X] [Module R X]
variable {B : Ball R V}
variable {S : Submodule R V} {T : Submodule R X}
variable {W : Window B X} {d : HZ}

namespace Ball

/-- A subspace stable by hyperintegers, with internal covers. -/
structure Pure (B : Ball R V) (S : Submodule R V) : Prop where
  hz_mem (a : HZ) {v} : v ∈ S → B.hz a v ∈ S
  cover {d : HZ} (hd : Den d) {v} (hv : v ∈ S) : ∃ y ∈ S, v - B.hz d y ∈ B.b d.intReal

theorem pure_iSup {ι : Sort*} {s : ι → Submodule R V} (h : ∀ i, B.Pure (s i)) :
    B.Pure (⨆ i, s i) where
  hz_mem a := by
    change _ ≤ Submodule.comap (B.hz a) (⨆ i, s i)
    exact iSup_le fun i _ hv => Submodule.mem_iSup_of_mem i ((h i).hz_mem a hv)
  cover {d} hd {v} hv := by
    refine Submodule.iSup_induction s (motive := fun v => ∃ y ∈ ⨆ i, s i, v - B.hz d y ∈ B.b d.intReal)
      hv ?_ ⟨0, by simp⟩ ?_
    · intro i x hx
      obtain ⟨y,hy,h⟩ := (h i).cover hd hx
      exact ⟨y,Submodule.mem_iSup_of_mem i hy,h⟩
    · intro x y hx hy
      obtain ⟨a,ha,k⟩ := hx
      obtain ⟨b,hb,l⟩ := hy
      exact ⟨a+b,Submodule.add_mem _ ha hb, by
        rw [map_add,add_sub_add_comm]; exact Submodule.add_mem _ k l⟩

def sub (B : Ball R V) (S : Submodule R V) (p : B.Pure S) : Ball R S where
  hz := {
    toFun := fun a => (B.hz a).restrict (fun _ => p.hz_mem a)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  b r := (B.b r).submoduleOf S
  small hr hs hc h := fun hv => B.small hr hs hc h hv
  reflect hd _ hr _ := fun hv => B.reflect hd hr hv
  cover hd v := by
    obtain ⟨y,hy,k⟩ := p.cover hd v.property
    exact ⟨⟨y,hy⟩,k⟩

theorem pure_sub {U : Submodule R V} (p : B.Pure S) (q : B.Pure U) (h : U ≤ S) :
    (B.sub S p).Pure (U.submoduleOf S) where
  hz_mem a _ hv := q.hz_mem a hv
  cover hd _ hv := by
    obtain ⟨y,hy,k⟩ := q.cover hd hv
    exact ⟨⟨y,h hy⟩,hy,k⟩

def hzQ (p : B.Pure S) : HZ →+* Module.End R (V ⧸ S) where
  toFun a := S.mapQ S (B.hz a) (fun _ => p.hz_mem a)
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def mod (B : Ball R V) (S : Submodule R V) (p : B.Pure S) : Ball R (V ⧸ S) where
  hz := hzQ p
  b r := (B.b r).map S.mkQ
  small hr hs hc h := by
    rintro ⟨w,hw,rfl⟩
    exact ⟨_,B.small hr hs hc h hw,rfl⟩
  cover {d} hd v := by
    obtain ⟨v,rfl⟩ := S.mkQ_surjective v
    obtain ⟨y,k⟩ := B.cover hd v
    exact ⟨S.mkQ y,_,k,S.mkQ.map_sub v _⟩
  reflect {d} hd {r} hr {v} := by
    obtain ⟨v,rfl⟩ := S.mkQ_surjective v
    rintro ⟨w,hw,e⟩
    change _ = S.mkQ (B.hz d v) at e
    have subS : B.hz d v - w ∈ S :=
      (Submodule.Quotient.mk_eq_zero _).mp (by rw [← Submodule.mkQ_apply, map_sub, e, sub_self])
    obtain ⟨y,hy,k⟩ := p.cover hd subS
    refine ⟨v-y, B.reflect hd hr ?_, ?_⟩
    · have h₀ : d.intReal ≤ d.intReal*r := le_mul_of_one_le_right (zero_le_one.trans hd.one_le) hr
      rw [map_sub]
      simpa only [sub_right_comm (B.hz d v) w,sub_add_cancel] using Submodule.add_mem _
        (B.mono hd.one_le h₀ k) hw
    · have : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
      rw [map_sub, this, sub_zero]

end Ball


/-- Descend a linear map through a surjective map, given kernel compatibility. -/
theorem factor_linear {Y : Type} [AddCommGroup Y] [Module R Y]
    (f : V →ₗ[R] X) (hf : Surjective f) (g : V →ₗ[R] Y) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ u : X →ₗ[R] Y, ∀ x, u (f x) = g x := by
  choose s r using show Surjective f from hf
  have eq (x) : g (s (f x)) = g x := by
    rw [← sub_eq_zero, ← map_sub]
    exact h _ (by simp [r])
  refine ⟨⟨⟨fun x => g (s x),?_⟩,?_⟩,eq⟩
  · intro x y
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    rw [← map_add, eq, eq, eq, map_add]
  · intro c x
    obtain ⟨a,rfl⟩ := hf x
    change g (s _) = c • g (s _)
    rw [← map_smul, eq, eq, map_smul]

namespace Window

/-- Image of a raw submodule inside the window. -/
def pigment (W : Window B X) (S : Submodule R V) : Submodule R X :=
  (S.submoduleOf (B.b topCut)).map W.π

theorem exists_pigment {x} (hx : x ∈ W.pigment S) :
    ∃ v : B.b topCut, v.val ∈ S ∧ W.π v = x := hx

theorem pigment_π (W : Window B X) (v : B.b topCut) (hv : v.val ∈ S) :
    W.π v ∈ W.pigment S := ⟨v,hv,rfl⟩

theorem Rep.pigment (p : B.Pure S) {x v} (h : W.Rep d v x) (hd : Den d) (hv : v ∈ S) :
    x ∈ W.pigment S := by
  obtain ⟨y,hy,k⟩ := p.cover hd hv
  have hx : y ∈ B.b topCut := (B.hz_mem_iff hd topCut_ge).1 (by
    simpa using Submodule.sub_mem _ (h.mem hd) (B.shifted_le hd k))
  exact ⟨⟨y,hx⟩, hy, ((W.rep_π d ⟨y,hx⟩).change k).unique h hd⟩

def sub (W : Window B X) (p : B.Pure S) (e : W.pigment S = T) :
    Window (B.sub S p) T where
  π := {
    toFun := fun v => ⟨W.π ⟨v.val,v.property⟩,e ▸ W.pigment_π ⟨v.val,v.property⟩ v.val.property⟩
    map_add' := fun a b => Subtype.ext (W.π.map_add ⟨a.val,a.property⟩ ⟨b.val,b.property⟩)
    map_smul' := fun c a => Subtype.ext (W.π.map_smul c ⟨a.val,a.property⟩)
  }
  surj := by
    rintro ⟨x,h⟩
    have hx : x ∈ W.pigment S := e.symm ▸ h
    obtain ⟨v,hv,he⟩ := exists_pigment hx
    exact ⟨⟨⟨v,hv⟩,v.property⟩,Subtype.ext he⟩
  eq_zero v := Subtype.ext_iff.trans (W.eq_zero ⟨v.val,v.property⟩)


theorem of_sub_rep (p : B.Pure S) (e : W.pigment S = T) {v : S} {x : T}
    (h : (W.sub p e).Rep d v x) : W.Rep d v.val x.val := by
  obtain ⟨a,rfl,k⟩ := h
  exact ⟨⟨a.val,a.property⟩,rfl,k⟩

theorem sub_rep (p : B.Pure S) (e : W.pigment S = T) (hd : Den d) {v : S} {x : T} :
    (W.sub p e).Rep d v x ↔ W.Rep d v.val x.val := by
  refine ⟨of_sub_rep _ _,fun h => ?_⟩
  obtain ⟨w,hw⟩ := (W.sub p e).exists_rep d x
  exact hw.change ((h.eq_iff (of_sub_rep p e hw) hd).1 rfl)

theorem pigment_sub {U : Submodule R V} {R' : Submodule R X}
    (p : B.Pure S) (e : W.pigment S = T) (h : U ≤ S) (e' : W.pigment U = R') :
    (W.sub p e).pigment (U.submoduleOf S) = R'.submoduleOf T := by
  subst R'
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v.val,v.property⟩,hv,rfl⟩
  · intro x hx
    obtain ⟨v,hv,k⟩ := exists_pigment hx
    exact ⟨⟨⟨v,h hv⟩,v.property⟩,hv,Subtype.ext k⟩

private theorem mod_π_zero (e : W.pigment S = T) (v : B.b topCut) :
    T.mkQ (W.π v) = 0 ↔ S.mkQ v ∈ (B.b 1).map S.mkQ := by
  rw [show T.mkQ (W.π v) = 0 ↔ W.π v ∈ T from Submodule.Quotient.mk_eq_zero _, ← e]
  constructor
  · rintro ⟨w,hw,k⟩
    have : S.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
    exact ⟨(v-w).val,(W.eq_zero _).mp (by rw [map_sub,k,sub_self]),by rw [Submodule.coe_sub,map_sub,this,sub_zero]⟩
  · rintro ⟨a,ha,k⟩
    let b : B.b topCut := ⟨a,B.mono le_rfl topCut_ge ha⟩
    refine ⟨v-b, ?_, by rw [map_sub,(W.eq_zero b).mpr ha,sub_zero]⟩
    have : S.mkQ (v-b).val = 0 := by
      change S.mkQ (v.val-a) = 0
      rw [map_sub,k,sub_self]
    exact show (v-b).val ∈ S from (Submodule.Quotient.mk_eq_zero S).mp this


theorem mod_exists (p : B.Pure S) (e : W.pigment S = T) :
    ∃ P : Window (B.mod S p) (X ⧸ T), ∀ v : B.b topCut,
      P.π ⟨S.mkQ v,v,v.property,rfl⟩ = T.mkQ (W.π v) := by
  let f : B.b topCut →ₗ[R] (B.mod S p).b topCut :=
    S.mkQ.restrict fun x hx => ⟨x,hx,rfl⟩
  have hf : Surjective f := by
    rintro ⟨_,v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,rfl⟩
  obtain ⟨g,j⟩ := factor_linear f hf (T.mkQ.comp W.π) (by
    intro x hx
    have k : S.mkQ x = 0 := congrArg Subtype.val hx
    exact (mod_π_zero e x).mpr (k ▸ Submodule.zero_mem _))
  refine ⟨⟨g,?_,?_⟩,j⟩
  · intro x
    obtain ⟨y,rfl⟩ := T.mkQ_surjective x
    obtain ⟨v,rfl⟩ := W.surj y
    exact ⟨_, j v⟩
  · intro v
    obtain ⟨v,rfl⟩ := hf v
    rw [j]
    exact mod_π_zero e v

def mod (W : Window B X) (p : B.Pure S) (e : W.pigment S = T) :
    Window (B.mod S p) (X ⧸ T) :=
  (mod_exists p e).choose

theorem mod_π (p : B.Pure S) (e : W.pigment S = T) (v : B.b topCut) :
    (W.mod p e).π ⟨S.mkQ v,v,v.property,rfl⟩ = T.mkQ (W.π v) :=
  (mod_exists p e).choose_spec v

theorem Rep.mod_mk (p : B.Pure S) (e : W.pigment S = T) {v x} (h : W.Rep d v x) :
    (W.mod p e).Rep d (S.mkQ v) (T.mkQ x) := by
  obtain ⟨y,rfl,k⟩ := h
  exact ⟨_, mod_π p e y, _,k,S.mkQ.map_sub v _⟩

theorem Rep.mod_lift (p : B.Pure S) (e : W.pigment S = T) {v} {x : X}
    (hd : Den d) (h : (W.mod p e).Rep d v (T.mkQ x)) :
    ∃ w, S.mkQ w = v ∧ W.Rep d w x := by
  obtain ⟨w,k⟩ := W.exists_rep d x
  obtain ⟨y,hy,j⟩ := (h.eq_iff (k.mod_mk p e) hd).1 rfl
  exact ⟨y+w,by rw [map_add,j,sub_add_cancel],k.change (by simpa)⟩

end Window
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
