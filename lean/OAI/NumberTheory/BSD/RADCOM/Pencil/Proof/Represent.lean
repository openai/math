module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.ConeLex

/-!
# Extension proof: representing the cones

Step-down construction via a kernel, then assembly of the completed
pencil module (Lex part).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Proof

open HMat Sheet

variable {T : Tower} {C : Sheet}

/-- A cone representing all cones at u. -/
structure Rep (F : Pen T C) (u : HMat ℕ) (X : C.Ob) (x : Legs T C) : Prop
    extends Cone F F.dom X u x where
  inject {A a b} : (a :ₒ A ⟶ X) → (b :ₒ A ⟶ X) → EqCone F.dom u (pre x a) (pre x b) →
    a = b
  factor {A z} : Cone F F.dom A u z → ∃ a, (a :ₒ A ⟶ X) ∧ EqCone F.dom u (pre x a) z

def Representable (F : Pen T C) (u : HMat ℕ) : Prop := ∃ X x, Rep F u X x

variable [T.Laws] {F : Pen T C}
  {X : C.Ob} {u v w d : HMat ℕ} {s t : T.A} {x : Legs T C}

theorem rep_map (hf : F.Act) (hu : u ∈ F.dom) :
    Rep F u (F.obj u) (F.map u) where
  toCone := cone_map hf hu
  inject ha hb he := by
    have e := he.eq hu (T.one_at u)
    rwa [pre, pre, hf.map_one hu, Arr.id_comp ha.tgt, Arr.id_comp hb.tgt] at e
  factor hz := ⟨_,hz.on hu (T.one_at u),⟨fun hv => hz.one hu hv⟩⟩

omit [T.Laws] in
theorem representable_empty (h : F.dom = ∅) : Representable F u := by
  have emp {v} (hv : v ∈ F.dom) : False := by simp [h] at hv
  refine ⟨0,F.map u,⟨fun hv => (emp hv).elim, fun hv => (emp hv).elim,
      fun hv => (emp hv).elim⟩,?_,?_⟩
  · intro A a b ha hb _
    refine Arr.ext (by wt) (by wt) (fun e => ?_)
    have ha' : a e = 0 := by simpa [ha.tgt] using a.apply_mem e
    have hb' : b e = 0 := by simpa [hb.tgt] using b.apply_mem e
    exact ha'.trans hb'.symm
  · intro A z _
    exact ⟨A.zero 0,by wt,⟨fun hv => (emp hv).elim⟩⟩

/-- The representation descends one step using pencil Lex and an equalizer. -/
theorem Koszul.representable [C.Reg] (k : Koszul F F.dom u d s t)
    (test : HasTest F (u+d+d)) (above : Representable F (u+d)) : Representable F u := by
  obtain ⟨X,x,hx⟩ := above
  have hs := k.left_at u
  have ht := k.right_at u
  have hs' := k.left_at (u+d)
  have ht' := k.right_at (u+d)
  have h₁ := hx.toCone.pre (Y := X ⊞ X) (a := X.fst X) (by wt)
  have h₂ := hx.toCone.pre (Y := X ⊞ X) (a := X.snd X) (by wt)
  obtain ⟨Y,i,hi,hm,he,univ⟩ := test.equalizer (h₁.move ht') (h₂.move hs')
  obtain ⟨y,hy,es,et⟩ := k.lift (h₁.pre hi) (h₂.pre hi) he
  -- Coordinates of a map into Y are read off from the two moved cones.
  have first (a) :
      EqCone F.dom (u+d) (move (pre y a) s) (pre x (X.fst X ⊚ i ⊚ a)) := by
    rw [move_pre, ← pre_pre, ← pre_pre]
    exact es.pre a
  have second (a) :
      EqCone F.dom (u+d) (move (pre y a) t) (pre x (X.snd X ⊚ i ⊚ a)) := by
    rw [move_pre, ← pre_pre, ← pre_pre]
    exact et.pre a
  refine ⟨Y,y,hy,?_,?_⟩
  · intro A a b ha hb e
    have c₁ := hx.inject (A := A) (by wt) (by wt)
      ((first a).symm.trans ((e.move hs).trans (first b)))
    have c₂ := hx.inject (A := A) (by wt) (by wt)
      ((second a).symm.trans ((e.move ht).trans (second b)))
    have hpair := congrArg₂ Arr.pair c₁ c₂
    rwₒ [Arr.pair_eta, Arr.pair_eta] at hpair
    exact hm.cancel (by wt) (by wt) hpair
  · intro A z hz
    obtain ⟨a,ha,ea⟩ := hx.factor (hz.move hs)
    obtain ⟨b,hb,eb⟩ := hx.factor (hz.move ht)
    obtain ⟨c,hc,e⟩ := univ A (a.pair b) (by wt) (by
      rwₒ [← move_pre, ← move_pre _ _ s, pre_pre, pre_pre,
        Arr.fst_comp_pair, Arr.snd_comp_pair]
      apply (ea.move ht').trans
      rw [move_comm z]
      exact (eb.move hs').symm)
    refine ⟨c,hc,k.cancel (hy.pre hc) hz ((first c).trans ?_) ((second c).trans ?_)⟩
    · rwₒ [e, Arr.fst_comp_pair]
      exact ea
    · rwₒ [e, Arr.snd_comp_pair]
      exact eb

theorem representable [Steps] [C.Reg] (hf : F.RawLex) (hu : u.Width F.supp) :
    Representable F u :=
  descend_all hf (Representable F)
    (fun he _ => representable_empty he)
    (fun _ hu => ⟨_,_,rep_map hf.toAct hu⟩)
    (fun _ _ _ _ hu hon hs p => (koszul hf hu hon hs p).representable
      (hasTest hf ((hu.add (hs.width hon)).add (hs.width hon)))) u hu

/-! ## Assembly of the completion -/

/-- A system of representatives with induced arrows. -/
structure Realization (F G : Pen T C) (r : HMat ℕ → Legs T C) : Prop where
  supp : G.supp = F.supp
  dom : G.dom = all F.supp
  rep {u : HMat ℕ} : u ∈ G.dom → Rep F u (G.obj u) (r u)
  induce {u v : HMat ℕ} {s : T.A} : u ∈ G.dom → v ∈ G.dom → s ∈ T.H (v-u) →
    EqCone F.dom v (pre (r v) (G.map u v s)) (move (r u) s)

theorem exists_realization [Steps] [C.Reg] (hf : F.RawLex) :
    ∃ G r, Realization F G r ∧ G.EqOn F F.dom := by
  have ex : ∀ u ∈ all F.supp, ∃ X x, Rep F u X x ∧
      (u ∈ F.dom → X = F.obj u ∧ x = F.map u) := by
    intro u hu
    by_cases h : u ∈ F.dom
    · exact ⟨_,_,rep_map hf.toAct h,fun _ => ⟨rfl,rfl⟩⟩
    · obtain ⟨X,x,hx⟩ := representable hf hu
      exact ⟨X,x,hx,fun hu => (h hu).elim⟩
  let : Nonempty C.Ob := ⟨0⟩
  let : Nonempty (Legs T C) := ⟨F.map 0⟩
  choose! Y r rep base using ex
  have arrows : ∀ u v s, ∃ f, (f :ₒ Y u ⟶ Y v) ∧
      (u ∈ all F.supp → v ∈ all F.supp → s ∈ T.H (v-u) →
        EqCone F.dom v (pre (r v) f) (move (r u) s)) := by
    intro u v s
    by_cases h : u ∈ all F.supp ∧ v ∈ all F.supp ∧ s ∈ T.H (v-u)
    · obtain ⟨hu,hv,hs⟩ := h
      obtain ⟨f,hf,e⟩ := (rep v hv).factor ((rep u hu).toCone.move hs)
      exact ⟨f,hf,fun _ _ _ => e⟩
    · exact ⟨(Y u).zero (Y v), by wt, fun hu hv hs => (h ⟨hu,hv,hs⟩).elim⟩
  choose m on ind using arrows
  refine ⟨⟨F.supp, all F.supp, Y, m, on⟩, r,
    ⟨rfl,rfl,rep _,ind _ _ _⟩,
    fun hu => (base _ (hf.width hu) hu).1, ?_⟩
  intro u v s hu hv hs
  change m u v s = _
  obtain ⟨-,eu⟩ := base _ (hf.width hu) hu
  obtain ⟨ev,ev'⟩ := base _ (hf.width hv) hv
  have eq := (ind _ _ _ (hf.width hu) (hf.width hv) hs).eq hv (T.one_at v)
  rwa [eu, ev', pre, move, one_mul, hf.map_one hv, Arr.id_comp ((on ..).tgt.trans ev)] at eq

namespace Realization

variable {G : Pen T C} {r : HMat ℕ → Legs T C}

omit [T.Laws] in
theorem comp (h : Realization F G r) (hu : u ∈ G.dom) (hv : v ∈ G.dom)
    (hs : s ∈ T.H (v-u)) (a : C.Arr) :
    EqCone F.dom v (pre (r v) (G.map u v s ⊚ a)) (move (pre (r u) a) s) := by
  rw [← pre_pre]
  exact (h.induce hu hv hs).pre a

omit [T.Laws] in
theorem domain (h : Realization F G r) : Domain G.supp G.dom := by
  rw [h.supp, h.dom]; exact domain_all _

theorem act (h : Realization F G r) : G.Act where
  width := h.domain.width
  map_one {u} hu := by
    apply (h.rep hu).inject (G.map_on ..) (by wt)
    apply (h.induce hu hu (T.one_at u)).trans
    rw [move_one]
    exact (h.rep hu).toCone.pre_id.symm
  map_add hu hv hs ht := by
    apply (h.rep hv).inject (G.map_on ..) (by wt)
    apply (h.induce hu hv (Submodule.add_mem _ hs ht)).trans
    refine ⟨?_⟩
    intro w f hw hf
    rwₒ [move, pre, mul_add, Arr.comp_add]
    exact ((h.rep hu).add hw (T.comp_mem hf hs) (T.comp_mem hf ht)).trans
      (congrArg₂ (· + ·) ((h.induce hu hv hs).symm.eq hw hf) ((h.induce hu hv ht).symm.eq hw hf))
  map_comp hu hv hw hs ht := by
    apply (h.rep hw).inject (by wt) (G.map_on ..)
    apply (h.comp hv hw ht _).trans
    apply ((h.induce hu hv hs).move ht).trans
    rw [move_move]
    exact (h.induce hu hw (T.comp_mem ht hs)).symm

theorem lex [C.Reg] (h : Realization F G r) (hf : F.RawLex) : G.Lex where
  toDomain := h.domain
  map_one := h.act.map_one
  map_add := h.act.map_add
  map_comp := h.act.map_comp
  lexAt {u d s t} hu hon hs p := by
    have hv := h.domain.add_step hu hon hs
    have hw := h.domain.add_step hv hon hs
    rw [h.supp] at hon
    have k := koszul hf (show u ∈ all F.supp from h.dom ▸ hu) hon hs p
    refine test_lex h.act hu hv hw p ?_ ?_
    · intro X a b ha hb es et
      apply (h.rep hu).inject ha hb
      apply k.cancel ((h.rep hu).toCone.pre ha) ((h.rep hu).toCone.pre hb)
      · apply (h.comp hu hv (p.left_at u) a).symm.trans
        rw [es]
        exact h.comp hu hv (p.left_at u) b
      · apply (h.comp hu hv (p.right_at u) a).symm.trans
        rw [et]
        exact h.comp hu hv (p.right_at u) b
    · intro X a b ha hb he
      obtain ⟨z,hz,es,et⟩ := k.lift
        ((h.rep hv).toCone.pre ha) ((h.rep hv).toCone.pre hb) (by
          apply (h.comp hv hw (p.right_at _) a).symm.trans
          rw [he]
          exact h.comp hv hw (p.left_at _) b)
      obtain ⟨g,hg,e⟩ := (h.rep hu).factor hz
      refine ⟨g,(h.rep hv).inject (by wt) ha ?_,(h.rep hv).inject (by wt) hb ?_⟩
      · exact (h.comp hu hv (p.left_at u) g).trans ((e.move (p.left_at u)).trans es)
      · exact (h.comp hu hv (p.right_at u) g).trans ((e.move (p.right_at u)).trans et)

end Realization

theorem extension_lex [Steps] [C.Reg] (hf : F.RawLex) :
    ∃ G : Pen T C, G.supp = F.supp ∧ G.dom = all F.supp ∧ G.EqOn F F.dom ∧ G.Lex := by
  obtain ⟨G,_,h,e⟩ := exists_realization hf
  exact ⟨G,h.supp,h.dom,e,h.lex hf⟩

end OAI.NumberTheory.BSD.RADCOM.Pen.Proof
