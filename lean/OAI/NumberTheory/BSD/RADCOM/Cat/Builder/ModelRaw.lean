module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Model
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Display
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.RawAPI

/-!
# Simulating a model on a sheet

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed.Model

universe v w
variable {O : Type 1} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} (m : Model.{1,v,w,1} s)
  (Z : O) (hz : (⊤ : Cut Z) = ⊥)
variable {A B C : O}

theorem pair_inl (A B) :
    m.act (P.inl A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_right ..).symm

theorem pair_inr (A B) :
    m.act (P.inr A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_left ..).symm

def wires (A B) : AddSubgroup (m.El A →+ m.El B) where
  carrier := Set.range m.act
  zero_mem' := ⟨0, m.act_zero A B⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_add f g⟩
  neg_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_, m.act_neg f⟩

def raw (Z : O) (hz : (⊤ : Cut Z) = ⊥) : Raw O m.El where
  zero := Z
  plus := P.plus
  pair := m.pair
  wire := m.wires
  good U := U ∈ Set.range m.sub
  zero_subsingleton := m.subsingleton_el hz
  wire_id A := ⟨_, m.act_id A⟩
  wire_comp := by
    rintro A B C _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_comp f g⟩
  wire_inl A B := ⟨_, m.pair_inl A B⟩
  wire_inr A B := ⟨_, m.pair_inr A B⟩
  wire_fst A B := ⟨P.fst A B, rfl⟩
  wire_snd A B := ⟨P.snd A B, rfl⟩
  good_top A := ⟨_, m.sub_top A⟩
  good_bot A := ⟨_, m.sub_bot A⟩
  good_inf := by
    rintro A _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, m.sub_inf u v⟩
  good_map := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_map f u⟩
  good_comap := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_comap f u⟩

local notation "R" => m.raw Z hz

theorem admits (f : Hom A B) : (R).Admits (m.act f) := (R).admits_wire ⟨f,rfl⟩

theorem good (u : Cut A) : (R).good (m.sub u) := ⟨u,rfl⟩

def display : s.Display (R).sheet where
  obj := (R).obj
  arr f := (R).arrow _ (m.admits Z hz f)
  cut u := (R).cut _ (m.good Z hz u)
  arr_on _ := (R).arrow_on ..
  arr_id A :=
    ((R).arrow_congr (m.act_id A)).trans ((R).arrow_id _)
  arr_comp g f :=
    ((R).arrow_congr (m.act_comp g f)).trans
      ((R).arrow_comp _ (m.admits Z hz g) _ (m.admits Z hz f))
  arr_add f g :=
    ((R).arrow_congr (m.act_add f g)).trans
      ((R).arrow_add _ (m.admits Z hz f) _ (m.admits Z hz g))
  cut_top A :=
    ((R).cut_congr (m.sub_top A)).trans ((R).cut_top _)
  cut_bot A :=
    ((R).cut_congr (m.sub_bot A)).trans ((R).cut_bot _)
  cut_inf u v :=
    ((R).cut_congr (m.sub_inf u v)).trans ((R).cut_inf _ _ (m.good Z hz u) (m.good Z hz v))
  cut_map f u :=
    ((R).cut_congr (m.sub_map f u)).trans ((R).cut_map _ (m.admits Z hz f) _ (m.good Z hz u))
  cut_comap f v :=
    ((R).cut_congr (m.sub_comap f v)).trans ((R).cut_comap _ (m.admits Z hz f) _ (m.good Z hz v))

theorem simulation : (m.display Z hz).Simulation where
  obj_plus _ _ := rfl
  arr_inl A B := by
    refine Eq.trans ?_ ((R).arrow_inl A B)
    exact (R).arrow_congr (hf := m.admits Z hz _) (m.pair_inl A B)
  arr_inr A B := by
    refine Eq.trans ?_ ((R).arrow_inr A B)
    exact (R).arrow_congr (hf := m.admits Z hz _) (m.pair_inr A B)
  arr_fst _ _ := rfl
  arr_snd _ _ := rfl
  cut_le u v :=
    ((R).cut_le_cut _ _ (m.good Z hz u) (m.good Z hz v)).trans (m.sub_le u v)
  cut_surj {A} {_} h := by
    obtain ⟨U,hU,rfl⟩ := (R).exists_cut (A := A) h
    obtain ⟨u,rfl⟩ := hU
    exact ⟨u,rfl⟩
  obj_bij := ⟨(R).obj_injective, (R).obj_surjective⟩

theorem display_zero : (m.display Z hz).obj Z = 0 := rfl

theorem intersection (h : m.Intersection) : (m.display Z hz).Intersection := by
  intro A v S hv x hx hall
  obtain ⟨x,rfl⟩ := ((R).mem_full A x).mp hx
  refine ((R).single_mem_cut _ (m.good Z hz v) _).mpr (h v S hv x ?_)
  exact fun w hw => ((R).single_mem_cut _ (m.good Z hz w) _).mp (hall w hw)

end Seed.Model

end OAI.NumberTheory.BSD.RADCOM.Builder
