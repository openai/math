module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DSplit

/-! # Complexes of pairs -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx

open Function

structure Edge where
  a : Cx
  b : Cx
  f : a.Hom b

namespace Edge

variable {A B C D : Edge}

abbrev rel (A) := f A |>.fiber

structure Map (A B : Edge) where
  l : A.a.Hom B.a
  r : A.b.Hom B.b
  comm (i x) : B.f.f i (l.f i x) = r.f i (A.f.f i x)

def Map.rel (u : Map A B) : A.rel.Hom B.rel :=
  A.f.mapFiber B.f u.l u.r u.comm

def Map.Q (u : Map A B) : Prop := u.rel.QI

lemma Map.gap {u : Map A B} {n} (l : u.l.Gap n)
    (r : ∀ i, n = i+1 → u.r.Gap i) : u.rel.Gap n := by
  have r' : u.r.shift.Gap n := by
    cases n; exact Hom.shift_gap_zero _
    exact Hom.Gap.shift (r _ rfl)
  exact A.f.fiberSES.gap B.f.fiberSES
    (u := u.r.shift) (v := u.rel) (w := u.l)
    (fun i _ => Prod.ext (map_zero (u.l.f i)).symm rfl)
    (fun _ _ => rfl) r' l

lemma Map.qi {u : Map A B} (l : u.l.QI) (r : u.r.QI) : u.Q := by
  rw [Q,Hom.qi_iff]
  rw [Hom.qi_iff] at l r
  exact fun n => Map.gap (l n) (fun _ _ => r _)

structure Comm (u : Map A B) (v : Map C D) (s : Map A C) (t : Map B D) : Prop where
  l (i x) : t.l.f i (u.l.f i x) = v.l.f i (s.l.f i x)
  r (i x) : t.r.f i (u.r.f i x) = v.r.f i (s.r.f i x)

lemma Comm.rel {u : Map A B} {v : Map C D} {s : Map A C} {t : Map B D}
    (h : Comm u v s t) (i x) : t.rel.f i (u.rel.f i x) = v.rel.f i (s.rel.f i x) := by
  exact Prod.ext (h.l _ x.1) (by cases i; rfl; exact h.r _ x.2)

lemma Comm.iff {u : Map A B} {v : Map C D} {s : Map A C} {t : Map B D}
    (h : Comm u v s t) (qs : s.Q) (qt : t.Q) : u.Q ↔ v.Q := by
  have w : t.rel.comp u.rel = v.rel.comp s.rel := by
    ext; apply h.rel
  unfold Map.Q at *
  exact ⟨fun hu => qs.of_comp' (w ▸ qt.comp hu), fun hv => qt.of_comp (w.symm ▸ hv.comp qs)⟩

lemma Map.transfer {u : Map A B} (q : u.Q) (bs : ∀ i, Surjective (B.f.H i))
    (i) (b : B.a.H i) (x : A.b.H i) (hx : B.f.H i b = u.r.H i x) :
    ∃! a, u.l.H i a = b ∧ A.f.H i a = x := by
  have o (z) : B.f.outFiber.H i (u.rel.H i z) = u.l.H i (A.f.outFiber.H i z) :=
    Hom.out_map ..
  have lift : ∃ a, A.f.H i a = x := by
    apply (A.f.exact_loop i x).mp
    apply (q _).1
    rw [map_zero, Map.rel, Hom.map_loop]
    exact (B.f.exact_loop i _).mpr ⟨b,hx⟩
  obtain ⟨a₀,rfl⟩ := lift
  obtain ⟨y,hy⟩ := (B.f.exact_out i (b - u.l.H i a₀)).mp
    (by rw [map_sub, hx, comm_H u.comm, sub_self])
  obtain ⟨z,rfl⟩ := (q _).2 y
  rw [o] at hy
  have : ∃ a, u.l.H i a = b ∧ A.f.H i a = A.f.H i a₀ :=
    ⟨A.f.outFiber.H i z + a₀, by rw [map_add,hy,sub_add_cancel],
      by rw [map_add, (A.f.exact_out i).apply_apply_eq_zero,zero_add]⟩
  obtain ⟨a,rfl,ha⟩ := this
  refine ⟨a,⟨rfl,ha⟩,?_⟩
  have aux (n) : Injective (B.f.outFiber.H n) := by
    cases n
    · exact B.f.out_injective
    · apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨x,rfl⟩ := (B.f.exact_fiber _ _).mp hy
      exact (B.f.exact_loop _ _).mpr (bs _ x)
  rintro a' ⟨e,e'⟩
  obtain ⟨t,ht⟩ := (A.f.exact_out i (a' - a)).mp (by rw [map_sub,e',ha,sub_self])
  have : t = 0 := (q _).1 ((aux _) (by rw [o,ht,map_sub,e,sub_self,map_zero,map_zero]))
  rw [this,map_zero] at ht
  exact sub_eq_zero.mp ht.symm

lemma ses {u : Map A B} {v : Map B C} (l : SES u.l v.l) (r : SES u.r v.r) :
    SES u.rel v.rel := by
  have rs : SES u.r.shift v.r.shift
    | 0 => ⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => ⟨0,rfl⟩, fun _ => rfl⟩, fun _ => ⟨0,rfl⟩⟩
    | i+1 => r i
  intro i
  refine ⟨fun _ _ e => Prod.ext ((l i).inj (congrArg Prod.fst e))
    ((rs i).inj (congrArg Prod.snd e)), fun b => ⟨?_,?_⟩, fun c => ?_⟩
  · intro e
    obtain ⟨x,hx⟩ := ((l i).exact b.1).mp (congrArg Prod.fst e)
    obtain ⟨y,hy⟩ := ((rs i).exact b.2).mp (congrArg Prod.snd e)
    exact ⟨(x,y),Prod.ext hx hy⟩
  · rintro ⟨x,rfl⟩
    exact Prod.ext (l.comp x.1) (rs.comp x.2)
  obtain ⟨x,hx⟩ := (l i).surj c.1
  obtain ⟨y,hy⟩ := (rs i).surj c.2
  exact ⟨(x,y),Prod.ext hx hy⟩

lemma split {u : Map A B} {v : Map A C} {s : Map B D} {t : Map C D}
    (l : Split u.l v.l s.l t.l) (r : Split u.r v.r s.r t.r) :
    Split u.rel v.rel s.rel t.rel := by
  have rs : Split u.r.shift v.r.shift s.r.shift t.r.shift
    | 0 => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => ⟨0,rfl,rfl⟩, fun _ => ⟨0,rfl⟩⟩
    | i+1 => r i
  intro i
  refine ⟨fun a => Prod.ext ((l i).square a.1) ((rs i).square a.2), fun e e' => Prod.ext
    ((l i).sep (congrArg Prod.fst e) (congrArg Prod.fst e'))
    ((rs i).sep (congrArg Prod.snd e) (congrArg Prod.snd e')),
    fun b c e => ?_, fun d => ?_⟩
  · obtain ⟨x,hx,hx'⟩ := (l i).glue b.1 c.1 (congrArg Prod.fst e)
    obtain ⟨y,hy,hy'⟩ := (rs i).glue b.2 c.2 (congrArg Prod.snd e)
    exact ⟨(x,y),Prod.ext hx hy,Prod.ext hx' hy'⟩
  · obtain ⟨x,hx⟩ := (l i).surj d.1
    obtain ⟨y,hy⟩ := (rs i).surj d.2
    exact ⟨(x,y),Prod.ext hx hy⟩

abbrev ker (A : Edge) := A.f.kerCx

def embed (A : Edge) : A.ker.Hom A.rel where
  f _ := (A.f.kerIncl.f _).prod 0
  comm i x := Prod.ext rfl (by
    change A.b.shift.d i 0 + A.f.f i x.val = 0
    rw [map_zero,zero_add]; exact x.2)

lemma embed_qi {A : Edge} (h : ∀ i, Surjective (A.f.f i)) : A.embed.QI := by
  let u := A.f.mapFiber A.b.id A.f A.b.id (fun _ _ => rfl)
  have s : SES A.embed u := by
    intro i
    have snd (x : A.rel.X i) : (u.f i x).2 = x.2 := by cases i <;> rfl
    refine ⟨fun _ _ e => Subtype.ext (congrArg Prod.fst e), fun x => ⟨?_,?_⟩, fun x => ?_⟩
    · intro e
      exact ⟨⟨x.1,congrArg Prod.fst e⟩,Prod.ext rfl
        (((snd x).symm.trans (congrArg Prod.snd e)).symm)⟩
    · rintro ⟨x,rfl⟩
      exact Prod.ext x.2 (snd _)
    · obtain ⟨y,hy⟩ := h i x.1
      exact ⟨(y,x.2),Prod.ext hy (snd _)⟩
  have ac := A.b.id.qi_fiber.mp Hom.id_qi
  intro i
  refine ⟨?_,fun x => (s.exact_middle i x).mp ((ac _).allEq _ _)⟩
  cases i with
  | zero => exact s.injective
  | succ i =>
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (s.exact_left i x).mp hx
    rw [(ac i).allEq y 0,map_zero]

def Map.ker (u : Map A B) : A.ker.Hom B.ker where
  f i := ((u.l.f i).domRestrict (A.f.f i).ker).codRestrict (B.f.f i).ker (by
    intro x
    change B.f.f i (u.l.f i x.val) = 0
    rw [u.comm,show A.f.f _ _ = 0 from x.2,map_zero])
  comm _ _ := Subtype.ext (u.l.comm ..)

lemma Map.q_of_ker {u : Map A B} (a : ∀ i, Surjective (A.f.f i))
    (b : ∀ i, Surjective (B.f.f i)) (q : u.ker.QI) : u.Q := by
  have : u.rel.comp A.embed = B.embed.comp u.ker := by
    -- ext through Hom
    apply Cx.Hom.ext
    funext i
    apply AddMonoidHom.ext
    intro x
    exact Prod.ext rfl (map_zero (u.r.shift.f i))
  exact (embed_qi a).of_comp' (this.symm ▸ (embed_qi b).comp q)

end Edge
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx
