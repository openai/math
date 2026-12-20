module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Reach

/-!
# Extension proof: cones and descent

We work with unbundled families of arrows, comparing only legs
corresponding to valid sections ending in the domain under
consideration.

Main result `Reach.extend`: any cone over a reached domain extends,
uniquely by `Reach.eq`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Proof

open HMat Sheet

abbrev Legs (T : Tower) (C : Sheet) := HMat ℕ → T.A → C.Arr

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {D E : Set (HMat ℕ)} {X Y : C.Ob} {u v w : HMat ℕ} {s t f g : T.A}
  {x y z : Legs T C}

/-- Cone based at object X and width u. Legs to the pencil module
values indexed by sections. -/
structure Cone (F : Pen T C) (D : Set (HMat ℕ)) (X : C.Ob) (u : HMat ℕ)
    (x : Legs T C) : Prop where
  on {v : HMat ℕ} {f : T.A} : v ∈ D → f ∈ T.H (v-u) → x v f :ₒ X ⟶ F.obj v
  add {v : HMat ℕ} {f g : T.A} : v ∈ D → f ∈ T.H (v-u) → g ∈ T.H (v-u) →
    x v (f+g) = x v f + x v g
  comp {v w : HMat ℕ} {f g : T.A} : v ∈ D → w ∈ D → f ∈ T.H (v-u) → g ∈ T.H (w-v) →
    F.map v w g ⊚ x v f = x w (g*f)

structure EqCone (D : Set (HMat ℕ)) (u : HMat ℕ) (x y : Legs T C) : Prop where
  eq {v : HMat ℕ} {f : T.A} : v ∈ D → f ∈ T.H (v-u) → x v f = y v f

theorem Cone.mono (h : Cone F D X u x) (hE : E ⊆ D) : Cone F E X u x where
  on hv := h.on (hE hv)
  add hv := h.add (hE hv)
  comp hv hw := h.comp (hE hv) (hE hw)

theorem EqCone.mono (h : EqCone D u x y) (hE : E ⊆ D) :
    EqCone E u x y := ⟨fun hv => h.eq (hE hv)⟩

theorem EqCone.refl : EqCone D u x x := ⟨fun _ _ => rfl⟩
theorem EqCone.symm (h : EqCone D u x y) : EqCone D u y x :=
  ⟨fun hv hf => (h.eq hv hf).symm⟩
theorem EqCone.trans (h : EqCone D u x y) (i : EqCone D u y z) : EqCone D u x z :=
  ⟨fun hv hf => (h.eq hv hf).trans (i.eq hv hf)⟩

def pre (x : Legs T C) (a : C.Arr) : Legs T C := fun v f => x v f ⊚ a
def move (x : Legs T C) (s : T.A) : Legs T C := fun v f => x v (f*s)

theorem pre_pre (x : Legs T C) (a b : C.Arr) :
    pre (pre x a) b = pre x (a ⊚ b) := by
  funext v f; exact Arr.comp_assoc ..

theorem move_move (x : Legs T C) (s t : T.A) :
    move (move x s) t = move x (t*s) := by
  funext v f; simp [move, mul_assoc]

theorem move_comm (x : Legs T C) (s t : T.A) :
    move (move x s) t = move (move x t) s := by
  rw [move_move, move_move, mul_comm]

theorem move_one (x : Legs T C) : move x 1 = x := by
  funext v f; simp [move]

theorem move_pre (x : Legs T C) (a : C.Arr) (s : T.A) :
    move (pre x a) s = pre (move x s) a := rfl

theorem cone_map (hf : F.Act) (hu : u ∈ F.dom) :
    Cone F F.dom (F.obj u) u (F.map u) where
  on _ _ := F.map_on ..
  add := hf.map_add hu
  comp := hf.map_comp hu

theorem Cone.pre (h : Cone F D X u x) {a : C.Arr} (ha : a :ₒ Y ⟶ X) :
    Cone F D Y u (pre x a) where
  on hv hf := ⟨ha.src,(h.on hv hf).tgt⟩
  add hv hf hg := by
    have := h.on hv hf
    have := h.on hv hg
    unfold Proof.pre
    rwₒ [h.add hv hf hg, Arr.add_comp]
  comp hv hw hf hg := by
    unfold Proof.pre
    rw [← Arr.comp_assoc, h.comp hv hw hf hg]

theorem Cone.pre_id (h : Cone F D X u x) : EqCone D u (Proof.pre x X.id) x :=
  ⟨fun hv hf => Arr.comp_id (h.on hv hf).src⟩

theorem EqCone.pre (h : EqCone D u x y) (a : C.Arr) :
    EqCone D u (pre x a) (pre y a) :=
  ⟨fun hv hf => congrArg (· ⊚ a) (h.eq hv hf)⟩

variable [T.Laws]

theorem Cone.move (h : Cone F D X u x) (hs : s ∈ T.H (v-u)) :
    Cone F D X v (move x s) where
  on hw hf := h.on hw (T.comp_mem hf hs)
  add hw hf hg := by
    unfold Proof.move
    rw [add_mul]
    exact h.add hw (T.comp_mem hf hs) (T.comp_mem hg hs)
  comp hw hw' hf hg := by
    unfold Proof.move
    rw [h.comp hw hw' (T.comp_mem hf hs) hg, mul_assoc]

theorem EqCone.move (h : EqCone D u x y) (hs : s ∈ T.H (v-u)) :
    EqCone D v (move x s) (move y s) :=
  ⟨fun hv hf => h.eq hv (T.comp_mem hf hs)⟩

theorem Cone.one (h : Cone F D X u x) (hu : u ∈ D) (hv : v ∈ D) (hf : f ∈ T.H (v-u)) :
    F.map u v f ⊚ x u 1 = x v f := by
  rw [h.comp hu hv (T.one_at u) hf, mul_one]

/-! ## Descent -/

theorem Reach.eq (h : Reach F D) (hx : Cone F F.dom X u x) (hy : Cone F F.dom X u y)
    (he : EqCone D u x y) : EqCone F.dom u x y where
  eq hv hf := by
    refine h.detect hv (hx.on hv hf) (hy.on hv hf) ?_
    intro w hw g hg
    rw [hx.comp hv (h.sub hw) hf hg, hy.comp hv (h.sub hw) hf hg]
    exact he.eq hw (T.comp_mem hg hf)

/-- A leg compatible with projection to D, as needed for extending x. -/
structure Projects (F : Pen T C) (D : Set (HMat ℕ)) (X : C.Ob) (x : Legs T C)
    (v : HMat ℕ) (f : T.A) (a : C.Arr) : Prop where
  on : a :ₒ X ⟶ F.obj v
  comp {w : HMat ℕ} {g : T.A} : w ∈ D → g ∈ T.H (w-v) → F.map v w g ⊚ a = x w (g*f)

variable {a b : C.Arr}

omit [T.Laws] in
theorem Cone.projects (hx : Cone F D X u x) (hv : v ∈ D) (hf : f ∈ T.H (v-u)) :
    Projects F D X x v f (x v f) :=
  ⟨hx.on hv hf, fun hw => hx.comp hv hw hf⟩

theorem Projects.unique (ha : Projects F D X x v f a) (hb : Projects F D X x v f b)
    (h : Reach F D) (hv : v ∈ F.dom) : a = b :=
  h.detect hv ha.on hb.on (fun _ hw _ hg => (ha.comp hw hg).trans (hb.comp hw hg).symm)

theorem Projects.map (ha : Projects F D X x v f a)
    (h : Reach F D) (hv : v ∈ F.dom) (hw : w ∈ F.dom) (hg : g ∈ T.H (w-v)) :
    Projects F D X x w (g*f) (F.map v w g ⊚ a) where
  on := ⟨ha.on.src,F.tgt_map ..⟩
  comp hw' hg' := by
    rw [← Arr.comp_assoc, h.map_comp hv hw (h.sub hw') hg hg',
      ha.comp hw' (T.comp_mem hg' hg), mul_assoc]

theorem Projects.add (ha : Projects F D X x v f a) (hb : Projects F D X x v g b)
    (hx : Cone F D X u x) (hf : f ∈ T.H (v-u)) (hg : g ∈ T.H (v-u)) :
    Projects F D X x v (f+g) (a+b) where
  on := ⟨ha.on.src,ha.on.tgt⟩
  comp hw hr := by
    have := ha.on
    have := hb.on
    rwₒ [Arr.comp_add, ha.comp hw hr, hb.comp hw hr, mul_add,
      hx.add hw (T.comp_mem hr hf) (T.comp_mem hr hg)]

/-- Descend one projecting leg through a pencil. -/
theorem Reach.step (h : Reach F D) (hx : Cone F D X u x)
    {d : HMat ℕ} (p : Uniform F d s t)
    (hv : v ∈ F.dom) (hf : f ∈ T.H (v-u))
    (ha : Projects F D X x (v+d) (s*f) a)
    (hb : Projects F D X x (v+d) (t*f) b) :
    ∃ c, Projects F D X x v f c := by
  have hv₁ := p.step hv
  have hv₂ := p.step hv₁
  have pa := ha.map h hv₁ hv₂ (p.right_at _)
  have pb := hb.map h hv₁ hv₂ (p.left_at _)
  rw [mul_left_comm] at pa
  obtain ⟨c,hc,rfl,rfl⟩ := col_lift (p.lex hv) ha.on hb.on (pa.unique pb h hv₂)
  refine ⟨c,hc,?_⟩
  intro w g hw hg
  have hw₀ := h.sub hw
  have hw₁ := p.step hw₀
  have pj := hx.projects hw (T.comp_mem hg hf)
  have sq (r) (hr : r ∈ T.H d)
      (pr : Projects F D X x (v+d) (r*f) (F.map v (v+d) r ⊚ c)) :
      F.map w (w+d) r ⊚ (F.map v w g ⊚ c) =
      F.map w (w+d) r ⊚ x w (g*f) := by
    have hr₀ : r ∈ T.H (v+d-v) := by simpa using hr
    have hg₁ : g ∈ T.H (w+d-(v+d)) := by simpa using hg
    have hr₁ : r ∈ T.H (w+d-w) := by simpa using hr
    rw [← Arr.comp_assoc, h.map_square hv hw₀ hv₁ hw₁ hg hr₀ (by simp), Arr.comp_assoc]
    have pp := pr.map h hv₁ hw₁ hg₁
    rw [mul_left_comm] at pp
    exact pp.unique (pj.map h hw₀ hw₁ hr₁) h hw₁
  exact col_cancel (p.lex hw₀) (by wt) pj.on (sq s p.left ha) (sq t p.right hb)

theorem Reach.extend (h : Reach F D) (hx : Cone F D X u x) :
    ∃ y, Cone F F.dom X u y ∧ EqCone D u y x := by
  have legs : ∀ v ∈ F.dom, ∀ f ∈ T.H (v-u), ∃ a, Projects F D X x v f a := by
    refine h.descend (fun _ hv _ hf => ⟨_, hx.projects hv hf⟩) ?_
    intro v hv d s t p ih f hf
    obtain ⟨a,ha⟩ := ih _ (T.comp_mem (p.left_at v) hf)
    obtain ⟨b,hb⟩ := ih _ (T.comp_mem (p.right_at v) hf)
    exact h.step hx p hv hf ha hb
  let : Nonempty C.Arr := ⟨X.id⟩
  choose! y hy using legs
  refine ⟨y,⟨?_,?_,?_⟩,⟨?_⟩⟩
  · exact fun hv hf => (hy _ hv _ hf).on
  · intro v f g hv hf hg
    exact (hy _ hv _ (Submodule.add_mem _ hf hg)).unique
      ((hy _ hv _ hf).add (hy _ hv _ hg) hx hf hg) h hv
  · intro v w f g hv hw hf hg
    exact ((hy _ hv _ hf).map h hv hw hg).unique (hy _ hw _ (T.comp_mem hg hf)) h hw
  · intro v f hv hf
    exact (hy _ (h.sub hv) _ hf).unique (hx.projects hv hf) h (h.sub hv)

/-! ## Descent of natural transformations -/

omit [T.Laws] in
theorem hom_cone {G : Pen T C} {r : HMat ℕ → C.Arr} (hf : F.Act)
    (hr : F.HomOn G r D) (hD : D ⊆ F.dom) (hu : u ∈ F.dom) :
    Cone G D (F.obj u) u (fun v f => r v ⊚ F.map u v f) where
  on hv _ := ⟨F.src_map ..,(hr.on hv).tgt⟩
  add hv hs ht := by rwₒ [hf.map_add hu (hD hv) hs ht, Arr.comp_add]
  comp hv hw hs ht := by
    rw [← Arr.comp_assoc, hr.natural hv hw ht, Arr.comp_assoc, hf.map_comp hu (hD hv) (hD hw) hs ht]

/-- Fullness from cofinal domain. -/
theorem hom [Steps] {G : Pen T C} {r : HMat ℕ → C.Arr}
    (hf : F.Act) (hg : G.Lex) (hr : F.HomOn G r D)
    (hD : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    ∃ b, F.Hom G b ∧ Set.EqOn b r D := by
  have h := reach_cofinal hg (fun _ hw => (hD hw).2) hc
  have ex : ∀ u ∈ F.dom ∩ G.dom, ∃ a, (a :ₒ F.obj u ⟶ G.obj u) ∧
      ∀ v ∈ D, ∀ f ∈ T.H (v-u), G.map u v f ⊚ a = r v ⊚ F.map u v f := by
    intro u hu
    obtain ⟨x,hx,e⟩ := h.extend (hom_cone hf hr (fun _ hw => (hD hw).1) hu.1)
    exact ⟨_,hx.on hu.2 (T.one_at u),fun _ hv _ hf' =>
      (hx.one hu.2 (h.sub hv) hf').trans (e.eq hv hf')⟩
  let : Nonempty C.Arr := ⟨r 0⟩
  choose! b hb hb' using ex
  refine ⟨b,⟨hb _,?_⟩,?_⟩
  · intro u v s hu hv hs
    have := hb _ hu
    have := hb _ hv
    refine h.detect (X := F.obj u) hv.2 (by wt) (by wt) ?_
    intro w hw t ht
    rw [← Arr.comp_assoc, hg.map_comp hu.2 hv.2 (h.sub hw) hs ht,
      hb' u hu _ hw _ (T.comp_mem ht hs), ← Arr.comp_assoc, hb' v hv _ hw _ ht,
      Arr.comp_assoc, hf.map_comp hu.1 hv.1 (hD hw).1 hs ht]
  · intro u hu
    have e := hb' u (hD hu) u hu 1 (T.one_at u)
    rwa [hg.map_one (h.sub hu), Arr.id_comp (hb u (hD hu)).tgt,
      hf.map_one (hD hu).1, Arr.comp_id (hr.on hu).src] at e

end OAI.NumberTheory.BSD.RADCOM.Pen.Proof
