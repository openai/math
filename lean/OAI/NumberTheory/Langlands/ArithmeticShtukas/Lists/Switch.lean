module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Balance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# The replacement trick on a low wall

Use the *low* legs as the active block for a finite configuration of
placements. A specified adjacent wall must stay fast-moving on neither
leg. If one leg of the wall is low, swap that leg out of the block for a
high leg of the same absolute species off the wall.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications

variable {n : ℕ} {Emb : Type} (d : Lists n Emb)

/-- An active block suitable simultaneously for *all* finite placements in
alcoves (and all permutations). -/
structure Ready (J : d.Leg → Bool) : Prop where
  good : d.GoodHist J
  cyclic (θ : Equiv.Perm Emb) {f : Fold d.Leg} (h : d.LowOk f) : d.CycHist J θ f

/-- Low legs as active block. -/
def cold (i : d.Leg) := !(d.hi i)

variable {d} {f : Fold d.Leg} {θ : Equiv.Perm Emb}

lemma LowOk.cold_mem (i : d.Low) : Sum.inl i ∈ f.order.filter d.cold := by
  simp [f.mem,cold]

lemma LowOk.cold_map (h : d.LowOk f) :
    (f.order.filter d.cold).map (d.turned θ f.turn) = d.low := by
  change (f.order.filter (fun i => !(d.hi i))).map _ = _
  rw [h.order,List.map_ofFn]
  conv => rhs; rw [← List.ofFn_get d.low]
  congr 1
  funext i
  simp [turned,h.turn];rfl

@[simp] lemma turn_highFold_zero (d : Lists n Emb) :
    (d.highFold 0).turn = 0 := by
  ext i; cases i <;> rfl

lemma ready_of {J} (h : ∀ (θ : Equiv.Perm Emb) {f : Fold d.Leg}, d.LowOk f → d.CycHist J θ f) :
    d.Ready J := by
  refine ⟨?_, h⟩
  obtain ⟨l,r,w,hp⟩ := h 1 (d.lowOk_highFold 0)
  have e (k) : d.turned 1 k = d.letter := by funext; rw [turned,one_zpow];rfl
  change d.order.filter _ = _ at w
  rw [e,e] at hp
  rw [GoodHist,w,List.map_append]
  exact List.perm_append_comm.trans hp

theorem ready_cold (d : Lists n Emb) : d.Ready d.cold :=
  ready_of fun _ _ h => CycHist.of_perm (by rw [h.cold_map]; exact d.low_perm_high)

/-- Reformulation friendly to prefix cuts. -/
lemma CycHist.of_mapped {J : d.Leg → Bool} {l r : List (Letter Emb)}
    (h : (f.order.filter J).map (d.turned θ f.turn) = l ++ r)
    (hp : (r ++ l.map (Letter.map θ.symm)).Perm d.high) :
    d.CycHist J θ f := by
  obtain ⟨l',r',w,rfl,rfl⟩ := List.map_eq_append_iff.mp h
  refine ⟨l',r',w,?_⟩
  rw [List.map_map] at hp
  have e : d.turned θ (fun i => f.turn i - 1) =
      Letter.map θ.symm ∘ d.turned θ f.turn := by
    funext i
    rw [turned,Function.comp_apply,turned,sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one]
    rfl
  rwa [e]

/-- Active low block with one substitution. -/
def switch (d : Lists n Emb) (i : d.Low) (j : d.High) : d.Leg → Bool :=
  Sum.elim (· != i) (· == j)

private lemma remove_one {Leg : Type} {f : Fold Leg} {a : Leg} {J K : Leg → Bool}
    (ha : J a = true) (hn : K a = false) (e : ∀ b, b ≠ a → J b = K b) :
    ∃ l r, f.order.filter J = l ++ [a] ++ r ∧ f.order.filter K = l ++ r := by
  obtain ⟨l,r,w⟩ := List.append_of_mem (f.mem a)
  have h := f.nodup
  rw [w,List.nodup_append'] at h
  have el : l.filter J = l.filter K := List.filter_congr fun b hb =>
    e _ (by rintro rfl;exact h.2.2 hb List.mem_cons_self)
  have er : r.filter J = r.filter K := List.filter_congr fun b hb =>
    e _ (by rintro rfl;exact (List.nodup_cons.mp h.2.1).1 hb)
  exact ⟨l.filter K,r.filter K,by simp [w,ha,el,er], by simp [w,hn]⟩

theorem ready_switch {i : d.Low} {j : d.High} (e : d.highLetter j = d.low.get i) :
    d.Ready (d.switch i j) := by
  refine ready_of fun θ f h => ?_
  let K : d.Leg → Bool := Sum.elim (· != i) (fun _ => false)
  obtain ⟨l,r,w,m⟩ := remove_one (f:=f) (a:=Sum.inl i) (J:=d.cold) (K:=K) rfl
    (by simp [K]) (by rintro (_|_) <;> simp [K,cold])
  obtain ⟨t,s,v,n⟩ := remove_one (f:=f) (a:=Sum.inr j) (J:=d.switch i j) (K:=K)
    (by simp [switch]) rfl (by rintro (_|_) <;> simp [K,switch])
  let g := d.turned θ f.turn
  have ei : g (.inl i) = d.low.get i := by simp [g,turned,h.turn]; rfl
  have em : d.low = l.map g ++ [d.low.get i] ++ r.map g := calc
    _ = (f.order.filter d.cold).map g := h.cold_map.symm
    _ = _ := by simp [w,ei]
  obtain ⟨u,y,w',hp⟩ := d.cuts θ _ (f.turn (.inr j)) _ _ (t.map g) (s.map g) em
    (by rw [←List.map_append,←List.map_append,←m,n])
  refine CycHist.of_mapped ?_ (hp.trans d.low_perm_high)
  have ej : g (.inr j) =
      (d.low.get i).map (θ ^ f.turn (.inr j) : Equiv.Perm Emb) := by simp [g,turned,e]
  change (f.order.filter _).map g = _
  simp [v,ej,←w']

private lemma switch_off (hn : 2 ≤ n) (i : d.Low) (k : d.High) :
    ∃ J, d.Ready J ∧ J (.inl i) = false ∧ J (.inr k) = false := by
  obtain ⟨b,e⟩ := d.exists_block (d.low.get i)
  let x : Fin n := (d.pos.symm k).2
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩, by simp⟩⟩
  obtain ⟨y,ne⟩ := exists_ne x
  have hk : k ≠ d.pos (b,y) := by
    intro h
    apply ne
    rw [show x = (d.pos.symm k).2 from rfl,h,d.pos.symm_apply_apply]
  exact ⟨d.switch i (d.pos (b,y)), ready_switch (by rw [d.highLetter_pos,e]),
    by simp [switch],by simp [switch,hk]⟩

/-- An active block avoiding a specified wall with distinct turns. -/
theorem LowOk.ready_off (h : d.LowOk f) (hn : 2 ≤ n)
    {i j : d.Leg} (hne : f.turn i ≠ f.turn j) :
    ∃ J, d.Ready J ∧ J i = false ∧ J j = false := by
  rcases i with i | i <;> rcases j with j | j
  · simp [h.turn] at hne
  · exact switch_off hn i j
  · obtain ⟨J,hj,e,e'⟩ := switch_off hn j i
    exact ⟨J,hj,e',e⟩
  · exact ⟨_,d.ready_cold,rfl,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
